import Cover56Rank
import Mathlib.Tactic

namespace Cover56

open Finset Matrix Module
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open CoveringDesigns.BoundaryRank

abbrev LowSix (B : Blocks) := Low B 6
abbrev lowRow (B : Blocks) (x : LowSix B) : Fin 13 → ℝ := row B x.val

theorem low_card (B : Blocks) (h : CoverData B) :
    (lowPoints B 6).card = 15 + eta B 6 := by
  have hd := degree_balance B h.size h.degree
  norm_num at hd
  omega

theorem high_card_add_excess (B : Blocks) (h : CoverData B) :
    (highPoints B 6).card + eta B 6 = 41 := by
  have hpart : (highPoints B 6).card + (lowPoints B 6).card = 56 := by
    rw [highPoints, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
  rw [low_card B h] at hpart
  omega

theorem deficit_tight_of_charge (B : Blocks) (h : CoverData B)
    (heta : eta B 6 = 0) (hcharge : (regular B).card + 3 * positiveCount B 6 3 = 41)
    (x : LowSix B) : deficit B 6 3 x = 0 ∨ deficit B 6 3 x = 3 := by
  classical
  let H := highPoints B 6
  let good (y : Pt) := indexedDegree B y - 7 = 0 ∧
    ∀ l : LowSix B, excess B 3 l.val y = 0
  have hg : H.filter good = regular B := by
    ext y
    simp only [H, mem_filter, regularPoints]
    constructor <;> intro hy
    · have hdy := high_degree B 6 h.degree hy.1
      refine ⟨hy.1, by have := hy.2.1; omega, ?_⟩
      intro l
      have hn := low_ne_high B 6 l hy.1
      have hb := h.pair l.val y hn
      have he := hy.2.2 l
      simp [excess, hn] at he
      omega
    · refine ⟨hy.1, ?_, ?_⟩
      · rw [hy.2.1]
      · intro l
        have hn := low_ne_high B 6 l hy.1
        simp [excess, hn, hy.2.2 l]
  have hbad := DeficitCharging.bad_card_le H (univ : Finset (LowSix B))
    (fun y => indexedDegree B y - 7) (fun l y => excess B 3 l.val y)
  simp only [mem_univ, true_implies] at hbad
  change (H.filter (fun y => ¬ good y)).card ≤ eta B 6 + ∑ l, deficit B 6 3 l at hbad
  have hpart := filter_card_add_filter_neg_card_eq_card (s := H) (p := good)
  rw [hg] at hpart
  have hH : H.card = 41 := by
    have hh := high_card_add_excess B h
    change H.card + eta B 6 = 41 at hh
    omega
  let bound (l : LowSix B) := if 0 < deficit B 6 3 l then 3 else 0
  have hcap (l : LowSix B) : deficit B 6 3 l ≤ 3 :=
    deficit_le B (by decide : 3 < 6) h.size h.pair boundary_value l
  have hpoint (l : LowSix B) : deficit B 6 3 l ≤ bound l := by
    unfold bound
    have hl := hcap l
    split_ifs <;> omega
  have htot : (∑ l, bound l) = 3 * positiveCount B 6 3 := by
    simp [bound, positiveCount, ← sum_filter, Nat.mul_comm]
  by_contra hno
  push_neg at hno
  have hstrict : deficit B 6 3 x < bound x := by
    have hh := hcap x
    have hp : 0 < deficit B 6 3 x := by omega
    unfold bound
    rw [if_pos hp]
    omega
  have hsum : (∑ l, deficit B 6 3 l) < ∑ l, bound l :=
    sum_lt_sum (fun l _ => hpoint l) ⟨x, mem_univ x, hstrict⟩
  omega

private theorem low_eq_of_pair_eq_six (B : Blocks) (x y : LowSix B)
    (hxy : indexedSubsetDegree B {x.val,y.val} = 6) : lowRow B x = lowRow B y := by
  have hformula (i : Fin 13) :
      (lowRow B x i - lowRow B y i)^2 =
        lowRow B x i + lowRow B y i - 2 * (lowRow B x i * lowRow B y i) := by
    rcases row_binary B x.val i with hx | hx <;>
      rcases row_binary B y.val i with hy | hy <;> norm_num [lowRow,hx,hy]
  have hzero : (∑ i, (lowRow B x i - lowRow B y i)^2) = 0 := by
    simp_rw [hformula]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
    change (∑ i, row B x.val i) + (∑ i, row B y.val i) -
      2 * (∑ i, row B x.val i * row B y.val i) = 0
    rw [row_sum,row_sum,row_dot,low_degree,low_degree,hxy]
    norm_num
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ (univ : Finset (Fin 13))) =>
    sq_nonneg (lowRow B x j - lowRow B y j))).mp hzero i (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

private theorem low_pair_eq_six_of_row_eq (B : Blocks) (x y : LowSix B)
    (hxy : lowRow B x = lowRow B y) : indexedSubsetDegree B {x.val,y.val} = 6 := by
  have hd := row_dot B x.val y.val
  change (∑ i, lowRow B x i * lowRow B y i) = _ at hd
  rw [hxy] at hd
  have hsq (i : Fin 13) : lowRow B y i * lowRow B y i = lowRow B y i := by
    rcases row_binary B y.val i with hy | hy <;> simp [lowRow,hy]
  simp_rw [hsq] at hd
  change (∑ i, row B y.val i) = _ at hd
  rw [row_sum,low_degree] at hd
  exact_mod_cast hd.symm

/-- At equality, distinct low rows have intersection three. Every zero-deficit
row has exactly one other point with the same incidence support. -/
theorem tight_low_structure (B : Blocks) (h : CoverData B)
    (hrank : (lowPoints B 6).card + positiveCount B 6 3 = 2 * (incidence B 6).rank)
    (hdef : positiveCount B 6 3 ≤ 1 ∨
      ∀ x : LowSix B, deficit B 6 3 x = 0 ∨ deficit B 6 3 x = 3) :
    (∀ x y : LowSix B, lowRow B x ≠ lowRow B y →
      indexedSubsetDegree B {x.val,y.val} = 3) ∧
    (∀ x : LowSix B, deficit B 6 3 x = 0 →
      ∃ y : LowSix B, y ≠ x ∧ lowRow B y = lowRow B x ∧
        ∀ z : LowSix B, lowRow B z = lowRow B x → z = x ∨ z = y) ∧
    (∀ x : LowSix B, deficit B 6 3 x = 0 ∨ deficit B 6 3 x = 3) := by
  classical
  let E := excessMatrix B 6 3
  let δ : LowSix B → ℝ := fun x => deficit B 6 3 x
  let A := Matrix.diagonal (fun _ : LowSix B => (3 : ℝ)) + E
  let K := LinearMap.ker A.mulVecLin
  have hsym (x y : LowSix B) : E x y = E y x := by
    simp [E,excessMatrix,excess,eq_comm,BoundaryIncidence.pair_comm B]
  have hnn (x y : LowSix B) : 0 ≤ E x y := Nat.cast_nonneg _
  have hdiag (x : LowSix B) : E x x = 0 := by simp [E,excessMatrix,excess]
  have hδ (x : LowSix B) : 0 ≤ δ x := Nat.cast_nonneg _
  have hbal (x : LowSix B) : (∑ y, E x y) + δ x = 3 := by
    have hb := balance B h.size h.pair boundary_value x
    norm_num at hb
    exact hb
  have hK : LinearMap.ker ((incidence B 6) * (incidence B 6)ᵀ).mulVecLin = K := by
    rw [gram B h.pair]
    norm_num only [Nat.cast_ofNat, show (6 : ℝ) - 3 = 3 by norm_num]
    change LinearMap.ker (A + Matrix.of (fun _ _ => (3 : ℝ))).mulVecLin = K
    exact ker_add_constant_eq 3 3 E δ (by norm_num) (by norm_num) hsym hnn hδ hbal
  have hdim : (incidence B 6).rank + finrank ℝ K = (lowPoints B 6).card := by
    have hr := LinearMap.finrank_range_add_finrank_ker ((incidence B 6) * (incidence B 6)ᵀ).mulVecLin
    rw [hK] at hr
    have ht : ((incidence B 6) * (incidence B 6)ᵀ).rank + finrank ℝ K =
        Fintype.card (LowSix B) := by simpa [Matrix.rank] using hr
    simpa only [Matrix.rank_self_mul_transpose, Fintype.card_coe] using ht
  have hzeroCard : (univ.filter fun x : LowSix B => δ x = 0).card +
      positiveCount B 6 3 = (lowPoints B 6).card := by
    have he := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (LowSix B)))
      (p := fun x => δ x = 0)
    simpa [δ,positiveCount,Nat.pos_iff_ne_zero] using he
  have hnull := nullity_with_equality 3 E δ (by norm_num) hsym hnn hdiag hδ hbal
  have heq : 2 * finrank ℝ K = (univ.filter fun x : LowSix B => δ x = 0).card := by omega
  have htop := hnull.2 heq
  have hpairEq (x y : LowSix B) (hne : x ≠ y) (he : E x y = 0) :
      indexedSubsetDegree B {x.val,y.val} = 3 := by
    have hne' : x.val ≠ y.val := fun he' => hne (Subtype.ext he')
    have hl := h.pair _ _ hne'
    simp [E,excessMatrix,excess,hne'] at he
    omega
  have hEpos (x y : LowSix B) (hne : x ≠ y) (he : E x y = 3) :
      lowRow B x = lowRow B y := by
    have hne' : x.val ≠ y.val := fun he' => hne (Subtype.ext he')
    have hl := h.pair _ _ hne'
    have he' : ((indexedSubsetDegree B {x.val,y.val} - 3 : ℕ) : ℝ) = 3 := by
      simpa [E,excessMatrix,excess,hne'] using he
    have hn : indexedSubsetDegree B {x.val,y.val} - 3 = 3 := by exact_mod_cast he'
    exact low_eq_of_pair_eq_six B x y (by omega)
  have hzero (x : LowSix B) (hx : δ x = 0) :
      ∃ y : LowSix B, y ≠ x ∧ E x y = 3 ∧ ∀ z : LowSix B, z ≠ y → E x z = 0 := by
    obtain ⟨y,hy,hu⟩ := htop x (mem_filter.mpr ⟨mem_univ _, hx⟩)
    change 0 < E x y at hy
    have hone (z : LowSix B) (hz : z ≠ y) : E x z = 0 :=
      le_antisymm (le_of_not_gt fun hpos => hz (hu z hpos)) (hnn _ _)
    have hs : (∑ z, E x z) = E x y := by
      apply sum_eq_single y
      · intro z _ hz
        exact hone z hz
      · simp
    refine ⟨y,?_,?_,hone⟩
    · intro he
      subst y
      rw [hdiag] at hy
      exact (lt_irrefl _) hy
    · have hsum := hbal x
      rw [hs,hx,add_zero] at hsum
      exact hsum
  have td (x : LowSix B) : deficit B 6 3 x = 0 ∨ deficit B 6 3 x = 3 := by
    rcases hdef with hcount | hgiven
    · by_cases hx : deficit B 6 3 x = 0
      · exact Or.inl hx
      right
      have hex (y : LowSix B) (hy : y ≠ x) : deficit B 6 3 y = 0 := by
        by_contra hn
        let S := (univ : Finset (LowSix B)).filter (fun z => 0 < deficit B 6 3 z)
        have hS : S.card ≤ 1 := hcount
        have hxs : x ∈ S := mem_filter.mpr ⟨mem_univ _, by omega⟩
        have hys : y ∈ S := mem_filter.mpr ⟨mem_univ _, by omega⟩
        exact hy (Finset.card_le_one.mp hS y hys x hxs)
      have hz (y : LowSix B) : E x y = 0 := by
        by_cases he : y = x
        · subst y
          exact hdiag x
        have hy := hex y he
        obtain ⟨j,_,hj,hrest⟩ := hzero y (by simp [δ,hy])
        rw [hsym]
        by_cases hpartner : x = j
        · have hbig : 3 ≤ ∑ z, E x z :=
            calc
              3 = E x y := by
                rw [hpartner, hsym]
                exact hj.symm
              _ ≤ ∑ z, E x z := single_le_sum (fun z _ => hnn _ z) (mem_univ y)
          have hd : 0 < δ x := by
            dsimp [δ]
            exact_mod_cast (Nat.pos_of_ne_zero hx)
          linarith [hbal x]
        · exact hrest x hpartner
      have hb := hbal x
      simp only [hz, sum_const_zero, zero_add] at hb
      change (deficit B 6 3 x : ℝ) = 3 at hb
      exact_mod_cast hb
    · exact hgiven x
  refine ⟨?_,?_,td⟩
  · intro x y hne
    have hxy : x ≠ y := fun he => hne (congrArg (lowRow B) he)
    apply hpairEq x y hxy
    rcases td x with h0 | h3
    · obtain ⟨j,hjx,hj,hother⟩ := hzero x (by simp [δ,h0])
      have he : y ≠ j := by
        intro e
        subst y
        exact hne (hEpos x j hjx.symm hj)
      exact hother y he
    · have hs : (∑ z, E x z) = 0 := by
        have hb := hbal x
        have hd3 : δ x = 3 := by simp [δ,h3]
        rw [hd3] at hb
        linarith
      exact (sum_eq_zero_iff_of_nonneg (fun z (_ : z ∈ (univ : Finset (LowSix B))) =>
        hnn x z)).mp hs y (mem_univ y)
  · intro x h0
    obtain ⟨y,hy,hE,hother⟩ := hzero x (by simp [δ,h0])
    refine ⟨y,hy,(hEpos x y hy.symm hE).symm,?_⟩
    intro z hz
    by_cases he : z = x
    · exact Or.inl he
    apply Or.inr
    by_contra hzy
    have hm := hpairEq x z (fun hxz => he hxz.symm) (hother z hzy)
    have hn := low_pair_eq_six_of_row_eq B x z hz.symm
    omega

noncomputable def lowSupports (B : Blocks) : Finset (Fin 13 → ℝ) :=
  univ.image (lowRow B)

theorem low_supports_rank (B : Blocks) : (incidence B 6).rank ≤ (lowSupports B).card := by
  classical
  rw [Matrix.rank_eq_finrank_span_row]
  have he : Set.range (incidence B 6) = (lowSupports B : Set (Fin 13 → ℝ)) := by
    ext r
    simp [incidence,lowSupports,lowRow]
  change finrank ℝ (Submodule.span ℝ (Set.range (incidence B 6))) ≤ (lowSupports B).card
  rw [he]
  exact finrank_span_finset_le_card (R := ℝ) (lowSupports B)

theorem tight_rank_eq (B : Blocks) (h : CoverData B) {u : ℕ}
    (hu : corank B = u)
    (hn : 15 + eta B 6 + positiveCount B 6 3 = 2 * (13 - u)) :
    (lowPoints B 6).card + positiveCount B 6 3 = 2 * (incidence B 6).rank := by
  have hr := (incidence B 6).rank_le_card_width
  norm_num at hr
  rw [low_card B h]
  unfold corank at hu
  omega

theorem low_fibre_card (B : Blocks) (x : LowSix B)
    (ht :
      ∀ x : LowSix B, deficit B 6 3 x = 0 →
        ∃ y : LowSix B, y ≠ x ∧ lowRow B y = lowRow B x ∧
          ∀ z : LowSix B, lowRow B z = lowRow B x → z = x ∨ z = y)
    (hd : deficit B 6 3 x = 0 ∨ deficit B 6 3 x = 3)
    (h : CoverData B) :
    ((univ : Finset (LowSix B)).filter (fun z => lowRow B z = lowRow B x)).card =
      if deficit B 6 3 x = 0 then 2 else 1 := by
  classical
  rcases hd with h0 | h3
  · rw [if_pos h0]
    obtain ⟨y,hy,hyrow,honly⟩ := ht x h0
    have hfib : ((univ : Finset (LowSix B)).filter fun z => lowRow B z = lowRow B x) = {x,y} := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · exact honly z
      · rintro (rfl | rfl)
        · rfl
        · exact hyrow
    rw [hfib, card_pair hy.symm]
  · rw [if_neg (by omega)]
    have hfib : ((univ : Finset (LowSix B)).filter fun z => lowRow B z = lowRow B x) = {x} := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      refine ⟨fun he => ?_, fun e => congrArg (lowRow B) e⟩
      by_contra hne
      have hxz : x.val ≠ z.val := fun e => hne (Subtype.ext e.symm)
      have hz := low_pair_eq_six_of_row_eq B x z he.symm
      have hb := balance B h.size h.pair boundary_value x
      have hs : excessMatrix B 6 3 x z ≤ ∑ y, excessMatrix B 6 3 x y :=
        single_le_sum (f := fun y => excessMatrix B 6 3 x y)
          (fun y _ => Nat.cast_nonneg (excess B 3 x.val y.val)) (mem_univ z)
      have he : excessMatrix B 6 3 x z = (3 : ℝ) := by
        norm_num [excessMatrix, excess, hxz, hz]
      rw [he] at hs
      have hsum : ((∑ y : LowSix B, excessMatrix B 6 3 x y) + 3 : ℝ) = 3 := by
        simpa only [h3, Nat.cast_ofNat, show (6 : ℝ) - 3 = 3 by norm_num] using hb
      linarith
    rw [hfib, card_singleton]

theorem no_zero_deficit_odd (B : Blocks) (h : CoverData B)
    (heta : eta B 6 = 0) (hp : positiveCount B 6 3 = 0) : False := by
  classical
  let q (x y : LowSix B) := excess B 3 x.val y.val
  have hδ (x : LowSix B) : deficit B 6 3 x = 0 := by
    by_contra hn
    have hm : x ∈ (univ : Finset (LowSix B)).filter (fun z => 0 < deficit B 6 3 z) :=
      mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hpos := card_pos.mpr ⟨x,hm⟩
    change 0 < positiveCount B 6 3 at hpos
    omega
  have hrow (x : LowSix B) : (∑ y, q x y) = 3 := by
    have hb := balance B h.size h.pair boundary_value x
    rw [hδ x] at hb
    norm_num at hb
    change (∑ y, (q x y : ℝ)) = 3 at hb
    exact_mod_cast hb
  have hsym (x y : LowSix B) : q x y = q y x := by
    simp [q,excess,eq_comm,BoundaryIncidence.pair_comm B]
  have hsplit (x y : LowSix B) :
      q x y = (if x.val < y.val then q x y else 0) + (if y.val < x.val then q y x else 0) := by
    rcases lt_trichotomy x.val y.val with he | he | he
    · simp [he,not_lt_of_ge he.le]
    · have hxy : x = y := Subtype.ext he
      subst y
      simp [q,excess]
    · simp [he,not_lt_of_ge he.le,hsym x y]
  have htotal : (∑ x : LowSix B, ∑ y, q x y) = 45 := by
    calc
      (∑ x : LowSix B, ∑ y, q x y) = ∑ _x : LowSix B, (3 : ℕ) :=
        sum_congr rfl (fun x _ => hrow x)
      _ = 45 := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, low_card B h, heta]
        decide
  have hsum : (∑ x : LowSix B, ∑ y : LowSix B, q x y) =
      (∑ x : LowSix B, ∑ y : LowSix B, if x.val < y.val then q x y else 0) +
      (∑ x : LowSix B, ∑ y : LowSix B, if x.val < y.val then q x y else 0) := by
    conv_lhs => arg 2; ext x; arg 2; ext y; rw [hsplit x y]
    simp_rw [sum_add_distrib]
    congr 1
    exact sum_comm
  omega

end Cover56
