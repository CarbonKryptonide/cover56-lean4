import Cover56Low
import Cover56Gram
import Mathlib.Tactic

namespace Cover56

open Finset Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open CoveringDesigns.BoundaryRank

private theorem pair_eq_of_same_row (B : Blocks) (x y : Pt) (he : row B x = row B y) :
    indexedSubsetDegree B {x,y} = indexedDegree B x := by
  unfold indexedSubsetDegree indexedDegree
  congr 1
  ext i
  have hi : x ∈ B i ↔ y ∈ B i := by
    rw [← row_eq_one_iff B x i, ← row_eq_one_iff B y i, he]
  simp only [mem_filter,mem_univ,true_and,insert_subset_iff,singleton_subset_iff]
  exact ⟨And.left,fun h => ⟨h,hi.mp h⟩⟩

private theorem degree_seven_fibres_pair (B : Blocks) (h : CoverData B) (x y : Pt)
    (hx : x ∈ regular B) (hne : row B x ≠ row B y)
    (hcx : ((regular B).filter fun z => row B z = row B x).card = 8)
    (hcy : ((regular B).filter fun z => row B z = row B y).card = 8) :
    indexedSubsetDegree B {x,y} = 3 := by
  classical
  have hxy : x ≠ y := fun he => hne (congrArg (row B) he)
  have hmin := h.pair x y hxy
  by_contra hn
  have hlarge : 4 ≤ indexedSubsetDegree B {x,y} := by omega
  let F := (regular B).filter fun z => row B z = row B x
  let G := (regular B).filter fun z => row B z = row B y
  let f (z : Pt) := 3 + (if z ∈ F then 4 else 0) + (if z ∈ G then 1 else 0)
  have hdeg := regular_degree B 6 3 hx
  have hpoint (z : Pt) : f z ≤ indexedSubsetDegree B {x,z} := by
    by_cases hz : z ∈ F
    · have hf := (mem_filter.mp hz).2
      have hg : z ∉ G := fun he => hne (hf.symm.trans (mem_filter.mp he).2)
      rw [pair_eq_of_same_row B x z hf.symm, hdeg]
      simp [f,hz,hg]
    · by_cases hg : z ∈ G
      · have he := (mem_filter.mp hg).2
        have hpair : indexedSubsetDegree B {x,z} = indexedSubsetDegree B {x,y} := by
          have hz' := row_dot B x z
          have hy' := row_dot B x y
          rw [he,hy'] at hz'
          exact_mod_cast hz'.symm
        simpa [f,hz,hg,hpair] using hlarge
      · have hxz : x ≠ z := by
          intro he
          subst z
          exact hz (mem_filter.mpr ⟨hx,rfl⟩)
        simpa [f,hz,hg] using h.pair x z hxz
  have hs : (∑ z, f z) = 208 := by
    have hF : F.card = 8 := hcx
    have hG : G.card = 8 := hcy
    have hf : (∑ z : Pt, if z ∈ F then 4 else 0) = F.card * 4 := by simp
    have hg : (∑ z : Pt, if z ∈ G then 1 else 0) = G.card := by simp
    simp [f, sum_add_distrib, hf, hg, hF, hG]
  have ht := indexed_pair_sum_of_uniform B h.size x
  rw [hdeg] at ht
  have hh := sum_le_sum (fun z (_ : z ∈ univ) => hpoint z)
  rw [hs,ht] at hh
  omega

theorem no_corank_four (B : Blocks) (h : CoverData B) (hu : corank B = 4)
    (heta : eta B 6 = 0) (hp : positiveCount B 6 3 = 3)
    (hf : (regular B).card = 32) : False := by
  classical
  let F := regular B
  let S := F.image (row B)
  change F.card = 32 at hf
  have hn : ¬ ∃ i, F ⊆ B i := by
    rintro ⟨i,hi⟩
    have hc := card_le_card hi
    rw [h.size i] at hc
    exact (by omega : ¬ F.card ≤ 29) hc
  have hdim := regular_dimension B h
  rw [hu] at hdim
  have hF : F.Nonempty := card_pos.mp (by omega : 0 < F.card)
  have hS : S.card = 4 :=
    (boundary_supports B F hF (by decide : 1 ≤ 3) (by decide) h.covers (by simpa [F] using hdim) hn).1
  have hfib (r : Fin 13 → ℝ) (hr : r ∈ S) : (F.filter fun x => row B x = r).card = 8 := by
    have ha := regular_fibre_le B h r hr
    change (F.filter fun x => row B x = r).card ≤ 8 at ha
    apply le_antisymm ha
    by_contra hno
    have hlt : (F.filter fun x => row B x = r).card < 8 := by omega
    have hs := sum_lt_sum (s := S) (g := fun _ => (8 : ℕ))
      (fun r hr => regular_fibre_le B h r hr) ⟨r,hr,hlt⟩
    have hSum := card_eq_sum_card_image (row B) F
    change F.card = (∑ r ∈ S, (F.filter fun x => row B x = r).card) at hSum
    rw [← hSum, sum_const, hS] at hs
    norm_num at hs
    have hv : F.card < 32 := hs
    rw [hf] at hv
    exact (Nat.lt_irrefl 32) hv
  have hr := tight_rank_eq B h hu (by omega : 15 + eta B 6 + positiveCount B 6 3 = 2 * (13 - 4))
  have hcharge : (regular B).card + 3 * positiveCount B 6 3 = 41 := by
    change F.card + 3 * positiveCount B 6 3 = 41
    rw [hf,hp]
  have hLowPair := (tight_low_structure B h hr (Or.inr (deficit_tight_of_charge B h heta hcharge))).1
  have hLowCard : 9 ≤ (lowSupports B).card := by
    have hm := low_supports_rank B
    have hb := (incidence B 6).rank_le_card_width
    norm_num at hb
    unfold corank at hu
    omega
  obtain ⟨T,hT,hTcard⟩ := exists_subset_card_eq hLowCard
  let lowIndex : Fin 9 ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
  let highIndex : Fin 4 ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  have hchooseLow (i : Fin 9) : ∃ x : LowSix B, lowRow B x = (lowIndex i).val := by
    obtain ⟨x,_,he⟩ := mem_image.mp (hT (lowIndex i).property)
    exact ⟨x,he⟩
  have hchooseHigh (i : Fin 4) : ∃ x ∈ F, row B x = (highIndex i).val := by
    obtain ⟨x,hx,hr⟩ := mem_image.mp (highIndex i).property
    exact ⟨x,hx,hr⟩
  choose L hL using hchooseLow
  choose H hH hHr using hchooseHigh
  let rep (i : Fin 13) : Pt :=
    Fin.addCases (motive := fun _ => Pt) (fun i : Fin 9 => (L i).val) H i
  let R : Matrix (Fin 13) (Fin 13) ℝ := fun i => row B (rep i)
  have hleft (i : Fin 9) : rep (i.castAdd 4) = (L i).val := by simp [rep]
  have hright (i : Fin 4) : rep (i.natAdd 9) = H i := by simp [rep]
  have hidx (i : Fin 13) : (∃ j : Fin 9, i = j.castAdd 4) ∨ (∃ j : Fin 4, i = j.natAdd 9) := by
    refine Fin.addCases (motive := fun i : Fin (9+4) =>
      (∃ j : Fin 9, i = j.castAdd 4) ∨ (∃ j : Fin 4, i = j.natAdd 9)) ?_ ?_ i
    · intro j
      exact Or.inl ⟨j,rfl⟩
    · intro j
      exact Or.inr ⟨j,rfl⟩
  have hdeg (i : Fin 13) : (indexedDegree B (rep i) : ℝ) = corankFourDegree i := by
    rcases hidx i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [hleft,low_degree]
      simp [corankFourDegree,j.isLt]
    · rw [hright, regular_degree B 6 3 (hH j)]
      simp [corankFourDegree]
  have hpair (i j : Fin 13) (hne : i ≠ j) :
      indexedSubsetDegree B {rep i,rep j} = 3 := by
    rcases hidx i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases hidx j with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · rw [hleft,hleft]
      apply hLowPair
      intro he
      apply hne
      exact congrArg (Fin.castAdd 4) (lowIndex.injective (Subtype.ext ((hL a).symm.trans (he.trans (hL b)))))
    · rw [hleft,hright]
      exact (mem_filter.mp (hH b)).2.2 (L a)
    · rw [hright,hleft,BoundaryIncidence.pair_comm]
      exact (mem_filter.mp (hH a)).2.2 (L b)
    · rw [hright,hright]
      apply degree_seven_fibres_pair B h (H a) (H b) (hH a)
      · intro he
        apply hne
        exact congrArg (Fin.natAdd 9) (highIndex.injective (Subtype.ext ((hHr a).symm.trans (he.trans (hHr b)))))
      · rw [hHr a]
        exact hfib _ (highIndex a).property
      · rw [hHr b]
        exact hfib _ (highIndex b).property
  have hsum : R *ᵥ (1 : Fin 13 → ℝ) = corankFourDegree := by
    ext i
    simpa [R,Matrix.mulVec,dotProduct,Pi.one_apply,row_sum] using hdeg i
  have hgram : R * Rᵀ = (diagonal fun i => corankFourDegree i - 3) + corankFourBase := by
    ext i j
    change (∑ k, row B (rep i) k * row B (rep j) k) = _
    rw [row_dot]
    by_cases he : i = j
    · subst j
      rw [BoundaryIncidence.pair_self,hdeg]
      simp [corankFourBase]
    · rw [hpair i j he]
      simp [corankFourBase,Matrix.diagonal_apply,he]
  exact no_corank_four_gram R hsum hgram

end Cover56
