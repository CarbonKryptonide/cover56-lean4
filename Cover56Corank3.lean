import Cover56Rank
import CoveringDesigns.AffineCapacity.Cube
import Mathlib.Tactic

namespace Cover56

open Finset Module
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence

variable {ι : Type*} [Fintype ι]

/-- Four binary points with a two-dimensional space of differences form a square.
Coordinates where opposite corners agree are constant. -/
theorem binary_square_opposite (W : Submodule ℝ (ι → ℝ))
    (hW : finrank ℝ W ≤ 2) (S : Finset (ι → ℝ)) (hS : S.card = 4)
    (hbin : ∀ x ∈ S, ∀ i, x i = 0 ∨ x i = 1)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ W) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∀ i, x i = y i → ∀ z ∈ S, z i = x i := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  let U := W ⊓ LinearMap.ker (LinearMap.proj i)
  have hUi : U < W := by
    refine lt_iff_le_and_ne.mpr ⟨inf_le_left, ?_⟩
    intro he
    have hd : x - y ∈ U := he ▸ hdiff x hx y hy
    have hz : x i - y i = 0 := hd.2
    exact hi (sub_eq_zero.mp hz)
  have hu := Submodule.finrank_lt_finrank_of_lt hUi
  let bit (p : ι) (a : ↥S) : Bool := decide (a.val p = 1)
  have hbit (p : ι) (a b : ↥S) (he : bit p a = bit p b) : a.val p = b.val p := by
    rcases hbin a a.property p with h0 | h1 <;>
      rcases hbin b b.property p with k0 | k1 <;> simp_all [bit]
  have hni : ¬ Function.Injective (bit i) := by
    intro hinj
    have h := Fintype.card_le_of_injective (bit i) hinj
    simp [hS] at h
  unfold Function.Injective at hni
  push_neg at hni
  obtain ⟨a,b,hab,hab'⟩ := hni
  have habval : a.val ≠ b.val := fun h => hab' (Subtype.ext h)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp habval
  let V := U ⊓ LinearMap.ker (LinearMap.proj j)
  have hV : V < U := by
    refine lt_iff_le_and_ne.mpr ⟨inf_le_left, ?_⟩
    intro he
    have ha : a.val - b.val ∈ U :=
      ⟨hdiff _ a.property _ b.property, sub_eq_zero.mpr (hbit i a b hab)⟩
    have hv : a.val - b.val ∈ V := he ▸ ha
    have hz : a.val j - b.val j = 0 := hv.2
    exact hj (sub_eq_zero.mp hz)
  have hdV := Submodule.finrank_lt_finrank_of_lt hV
  have hzero : V = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  let proj : ↥S → Bool × Bool := fun a => (bit i a, bit j a)
  have hinj : Function.Injective proj := by
    intro a b he
    have hei := hbit i a b (congrArg Prod.fst he)
    have hej := hbit j a b (congrArg Prod.snd he)
    have hm : a.val - b.val ∈ V :=
      ⟨⟨hdiff _ a.property _ b.property, sub_eq_zero.mpr hei⟩, sub_eq_zero.mpr hej⟩
    rw [hzero] at hm
    exact Subtype.ext (sub_eq_zero.mp (by simpa using hm))
  have hsurj : Function.Surjective proj := by
    have he : (univ.image proj) = (univ : Finset (Bool × Bool)) := by
      apply eq_univ_of_card
      rw [card_image_of_injective _ hinj]
      simp [hS]
    intro q
    obtain ⟨z,_,hz⟩ := mem_image.mp (show q ∈ univ.image proj by rw [he]; exact mem_univ q)
    exact ⟨z,hz⟩
  obtain ⟨a,ha⟩ := hsurj (false,false)
  obtain ⟨b,hb⟩ := hsurj (false,true)
  obtain ⟨c,hc⟩ := hsurj (true,false)
  obtain ⟨d,hd⟩ := hsurj (true,true)
  have hai := congrArg Prod.fst ha
  have hbi := congrArg Prod.fst hb
  have hci := congrArg Prod.fst hc
  have hdi := congrArg Prod.fst hd
  have haj := congrArg Prod.snd ha
  have hbj := congrArg Prod.snd hb
  have hcj := congrArg Prod.snd hc
  have hdj := congrArg Prod.snd hd
  have hsum : a.val - b.val - (c.val - d.val) = 0 := by
    have hm : a.val - b.val - (c.val - d.val) ∈ V := by
      refine ⟨⟨W.sub_mem (hdiff _ a.property _ b.property) (hdiff _ c.property _ d.property), ?_⟩, ?_⟩
      · change a.val i - b.val i - (c.val i - d.val i) = 0
        rw [hbit i a b (hai.trans hbi.symm), hbit i c d (hci.trans hdi.symm)]
        ring
      · change a.val j - b.val j - (c.val j - d.val j) = 0
        rw [hbit j a c (haj.trans hcj.symm), hbit j b d (hbj.trans hdj.symm)]
        ring
    rw [hzero] at hm
    simpa using hm
  refine ⟨a,a.property,d,d.property,?_,?_⟩
  · intro he
    have hd' : proj a = proj d := congrArg proj (Subtype.ext he)
    simp [ha,hd] at hd'
  · intro p had z hz
    have hsp : a.val p - b.val p - (c.val p - d.val p) = 0 := congrFun hsum p
    have hbc : b.val p = a.val p ∧ c.val p = a.val p := by
      rcases hbin a a.property p with ha0 | ha1 <;>
        rcases hbin b b.property p with hb0 | hb1 <;>
        rcases hbin c c.property p with hc0 | hc1 <;> constructor <;> linarith
    let z' : ↥S := ⟨z,hz⟩
    obtain hz' : z' = a ∨ z' = b ∨ z' = c ∨ z' = d := by
      rcases he : proj z' with ⟨r,s⟩
      cases r <;> cases s
      · exact Or.inl (hinj (he.trans ha.symm))
      · exact Or.inr (Or.inl (hinj (he.trans hb.symm)))
      · exact Or.inr (Or.inr (Or.inl (hinj (he.trans hc.symm))))
      · exact Or.inr (Or.inr (Or.inr (hinj (he.trans hd.symm))))
    rcases hz' with he | he | he | he
    · exact (congrArg (fun q : ↥S => q.val p) he)
    · exact (congrArg (fun q : ↥S => q.val p) he).trans hbc.1
    · exact (congrArg (fun q : ↥S => q.val p) he).trans hbc.2
    · exact (congrArg (fun q : ↥S => q.val p) he).trans had.symm

theorem no_corank_three (B : Blocks) (h : CoverData B)
    (hu : corank B = 3) (hfmin : 26 ≤ (regular B).card)
    (_hfmax : (regular B).card ≤ 29) : False := by
  classical
  let F := regular B
  let L := lowPoints B 6
  let S := F.image (row B)
  let A := affineSpan ℝ (row B '' (F : Set Pt))
  have hA : Module.finrank ℝ A.direction ≤ 2 := by
    have hd := regular_dimension B h
    rw [hu] at hd
    change Module.finrank ℝ (affineSpan ℝ (row B '' (F : Set Pt))).direction ≤ 2
    rw [direction_affineSpan]
    exact hd
  have hsA : (S : Set (Fin 13 → ℝ)) ⊆ A := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show r ∈ S from hr)
    exact mem_affineSpan ℝ (Set.mem_image_of_mem (row B) hx)
  have hbin (r) (hr : r ∈ S) (i) : r i = 0 ∨ r i = 1 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    exact row_binary B x i
  have hcupper := binary_affine_card_le_pow A S hsA hbin
  have hclower := regular_bound_from_fibres B h
  change F.card ≤ S.card * 8 at hclower
  change 26 ≤ F.card at hfmin
  have hpow : 2 ^ Module.finrank ℝ A.direction ≤ 4 := by
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hA).trans (by decide)
  have hs4 : S.card = 4 := by have := hcupper.trans hpow; omega
  obtain ⟨r,hr,s,hs,hrs,hop⟩ := binary_square_opposite A.direction hA S hs4 hbin
    (fun _ hx _ hy => A.vsub_mem_direction (hsA hx) (hsA hy))
  obtain ⟨x,hx,he⟩ := mem_image.mp hr
  obtain ⟨y,hy,hf⟩ := mem_image.mp hs
  have hxy : x ≠ y := by intro e; subst y; exact hrs (he.symm.trans hf)
  let C := univ.filter (fun i : Fin 13 => row B x i = 1 ∧ row B y i = 1)
  let Z := univ.filter (fun i : Fin 13 => row B x i = 0 ∧ row B y i = 0)
  have hcommon (i) (hi : i ∈ C) : F ⊆ B i := by
    intro z hz
    have hxyi := (mem_filter.mp hi).2
    have heq : r i = s i := by rw [← he,← hf,hxyi.1,hxyi.2]
    apply (row_eq_one_iff B z i).mp
    rw [hop i heq (row B z) (mem_image_of_mem _ hz), ← he, hxyi.1]
  have hzeroF (i) (hi : i ∈ Z) : Disjoint F (B i) := by
    apply Finset.disjoint_left.mpr
    intro z hz hzB
    have hxyi := (mem_filter.mp hi).2
    have heq : r i = s i := by rw [← he,← hf,hxyi.1,hxyi.2]
    have hh := hop i heq (row B z) (mem_image_of_mem _ hz)
    rw [← he,hxyi.1,(row_eq_one_iff B z i).mpr hzB] at hh
    norm_num at hh
  have hlinear (v : Fin 13 → ℝ) :
      (∑ i ∈ C, v i) - ∑ i ∈ Z, v i =
      (∑ i, v i * row B x i) + (∑ i, v i * row B y i) - ∑ i, v i := by
    simp only [C,Z,sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases row_binary B x i with hx' | hx' <;>
      rcases row_binary B y i with hy' | hy' <;>
      simp [hx',hy']
  have hCZ : (C.card : ℝ) - Z.card = 1 := by
    have hh := hlinear (fun _ => 1)
    simp [row_sum,regular_degree B 6 3 hx,regular_degree B 6 3 hy] at hh
    linarith
  have hCcard : C = univ.filter (fun i => {x,y} ⊆ B i) := by
    ext i
    simp [C,row_eq_one_iff,insert_subset_iff,singleton_subset_iff]
  have hC3 : (3 : ℝ) ≤ C.card := by
    have hh : 3 ≤ C.card := by rw [hCcard,← indexedSubsetDegree]; exact h.pair x y hxy
    exact_mod_cast hh
  have hrow (z) (hz : z ∈ L) :
      (∑ i ∈ C, row B z i) = ∑ i ∈ Z, row B z i := by
    have hh := hlinear (row B z)
    have hxreg := (mem_filter.mp hx).2.2 (⟨z,hz⟩ : Low B 6)
    have hyreg := (mem_filter.mp hy).2.2 (⟨z,hz⟩ : Low B 6)
    rw [row_dot,row_dot,row_sum,hxreg,hyreg,low_degree B 6 ⟨z,hz⟩] at hh
    norm_num at hh
    linarith
  have hcol (i) : (∑ z ∈ L, row B z i) = ((B i ∩ L).card : ℝ) := by
    change (∑ z ∈ L, if z ∈ B i then (1 : ℝ) else 0) = _
    rw [← sum_filter]
    rw [show L.filter (fun z => z ∈ B i) = B i ∩ L by ext z; simp [and_comm]]
    simp
  have hinc :
      (∑ i ∈ C, ((B i ∩ L).card : ℝ)) = ∑ i ∈ Z, ((B i ∩ L).card : ℝ) := by
    calc
      (∑ i ∈ C, ((B i ∩ L).card : ℝ)) = ∑ i ∈ C, ∑ z ∈ L, row B z i := by simp_rw [hcol]
      _ = ∑ z ∈ L, ∑ i ∈ C, row B z i := sum_comm
      _ = ∑ z ∈ L, ∑ i ∈ Z, row B z i := sum_congr rfl hrow
      _ = ∑ i ∈ Z, ∑ z ∈ L, row B z i := sum_comm
      _ = ∑ i ∈ Z, ((B i ∩ L).card : ℝ) := by simp_rw [hcol]
  have hhigh : (highPoints B 6).card ≤ 41 := by
    have hdeg := degree_balance B h.size h.degree
    have hpart : (highPoints B 6).card + L.card = 56 := by
      change (univ \ L).card + L.card = 56
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
    norm_num at hdeg
    change 377 + L.card = 392 + eta B 6 at hdeg
    omega
  have hCu (i) (hi : i ∈ C) : ((B i ∩ L).card : ℝ) ≤ 3 := by
    have hd : Disjoint F (B i ∩ L) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact (mem_sdiff.mp (regular_mem_high B hz)).2 ((mem_inter.mp hz').2)
    have hs : F ∪ (B i ∩ L) ⊆ B i := union_subset (hcommon i hi) inter_subset_left
    have hh := card_le_card hs
    rw [card_union_of_disjoint hd,h.size] at hh
    exact_mod_cast (show (B i ∩ L).card ≤ 3 by omega)
  have hZl (i) (hi : i ∈ Z) : (14 : ℝ) ≤ (B i ∩ L).card := by
    have hd : Disjoint F (B i \ L) :=
      (hzeroF i hi).mono_right sdiff_subset
    have hs : F ∪ (B i \ L) ⊆ highPoints B 6 := by
      apply union_subset (regular_mem_high B)
      intro z hz
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
    have hh := (card_le_card hs).trans hhigh
    rw [card_union_of_disjoint hd] at hh
    have hBpart : (B i \ L).card + (B i ∩ L).card = 29 := by
      rw [show B i \ L = B i \ (B i ∩ L) by
          ext z
          simp only [mem_sdiff,mem_inter,not_and]
          tauto,
        card_sdiff_add_card_eq_card inter_subset_left,h.size]
    exact_mod_cast (show 14 ≤ (B i ∩ L).card by omega)
  have hCu' := sum_le_sum hCu
  have hZl' := sum_le_sum hZl
  simp only [sum_const, nsmul_eq_mul] at hCu' hZl'
  linarith

end Cover56

