import CoveringDesigns.SaturatedMatching.Split
import Mathlib.Tactic

namespace Cover56

open Finset CoveringDesigns CoveringDesigns.C20_11_3 CoveringDesigns.TwoKMinusTwo
open CoveringDesigns.SaturatedMatching

local notation "Point" => Fin 56
local notation "Block" => Finset Point

variable {C : Family Point} {p q : Point}

private theorem ground_size : Fintype.card Point = 2 * 29 - 2 := by decide

private theorem endpoint_bounds (s : Split C p q 29) (hC : IsCover C 29 3) :
    4 ≤ s.P.card ∧ 4 ≤ s.Q.card := by
  have hP := onlyBlocks_card_add_pair C p q
  have hQ := onlyBlocks_card_add_pair C q p
  rw [s.saturated] at hP
  rw [pair_degree_comm C q p, s.saturated] at hQ
  change s.P.card + 2 = degree C p at hP
  change s.Q.card + 2 = degree C q at hQ
  have hp := degree_ge_six ground_size (by decide : 9 ≤ 29) hC p
  have hq := degree_ge_six ground_size (by decide : 9 ≤ 29) hC q
  omega

private theorem initial_loss_arithmetic (u w n c d e : ℕ)
    (hu : 4 ≤ u) (hw : 4 ≤ w) (hb : u + w + n + 2 ≤ 13)
    (hc : c ≤ u*w) (hcount : d+e+2187 = 196*(u+w)+210*n+c) :
    d ≤ 27 := by
  have hu' : u ≤ 7 := by omega
  have hw' : w ≤ 7 := by omega
  interval_cases u <;> interval_cases w <;> norm_num at * <;> omega

private theorem initial_loss (s : Split C p q 29) (hC : IsCover C 29 3)
    (hb : C.card ≤ 13) : s.loss ≤ 27 := by
  obtain ⟨hp, hq⟩ := endpoint_bounds s hC
  have hparts := s.parts
  have hcap := s.exact_budget ground_size (by decide) hC
  norm_num [capacity] at hcap
  exact initial_loss_arithmetic _ _ _ _ _ _ hp hq (by omega)
    (s.cross_card_le ground_size (by decide) hC) hcap

private theorem split_no_second (s : Split C p q 29) (hC : IsCover C 29 3) (hb : C.card ≤ 13) :
    ∀ z, z ≠ p → z ≠ q → degree (star C q) z ≠ 2 := by
  intro z hzp hzq hsat
  have hz : z ∈ s.X ∪ s.Y := by rw [s.geometry.2.2.2]; simp [hzp,hzq]
  obtain ⟨E, hE, hw⟩ := second_partner_trace ground_size (by decide) hC s.endpoints
    s.left_mem s.right_mem s.union_eq s.inter_eq hz hsat
  have hcap := s.cap_Q hE
  have hl := s.loss_at hC (mem_onlyBlocks.mp hE).1
  change s.weight E = 29 - 2 at hw
  rw [hcap, hw] at hl
  norm_num [capacity] at hl
  have hbudget := initial_loss s hC hb
  omega

private theorem refined_arithmetic (u w n c d e : ℕ)
    (hu : 4 ≤ u) (hw : 4 ≤ w) (hb : u + w + n + 2 ≤ 13)
    (hc : c ≤ u*w) (hcount : d+e+2187 = 196*(u+w)+210*n+c)
    (h₁ : 26*c ≤ u*((w-2)*28)) (h₂ : 26*c ≤ w*((u-2)*28)) :
    n ≤ 3 ∧ d ≤ 19 ∧
      ((u = 4 ∧ w = 4) ∨ (u = 4 ∧ w = 5) ∨ (u = 5 ∧ w = 4)) := by
  have hu' : u ≤ 7 := by omega
  have hw' : w ≤ 7 := by omega
  interval_cases u <;> interval_cases w <;> norm_num at * <;> omega

private theorem refined_loss (s : Split C p q 29) (hC : IsCover C 29 3) (hb : C.card ≤ 13) :
    s.N.card ≤ 3 ∧ s.loss ≤ 19 ∧
      ((s.P.card = 4 ∧ s.Q.card = 4) ∨ (s.P.card = 4 ∧ s.Q.card = 5) ∨
        (s.P.card = 5 ∧ s.Q.card = 4)) := by
  obtain ⟨hp, hq⟩ := endpoint_bounds s hC
  have hparts := s.parts
  have hcap := s.exact_budget ground_size (by decide) hC
  have h₁ := s.refined_bound ground_size (by decide) hC (by omega) (split_no_second s hC hb)
  have h₂ := s.swap.refined_bound ground_size (by decide) hC (by simpa using (by omega : 2 ≤ s.P.card))
    (split_no_second s.swap hC hb)
  simp only [Split.swap_crosses, Split.swap_P, Split.swap_Q] at h₂
  norm_num [capacity] at hcap h₁ h₂
  exact refined_arithmetic _ _ _ _ _ _ hp hq (by omega)
    (s.cross_card_le ground_size (by decide) hC) hcap h₁ h₂

/-! The separation argument adapts `SaturatedMatching.Separation` by Rob Gardiner
to the 56-point capacity and loss bounds. -/

private theorem saturated_matching (hC : IsCover C 29 3) (hb : C.card ≤ 13)
    (hpq : p ≠ q) (hs : degree (star C p) q = 2) :
    ∀ z, z ≠ q → degree (star C q) z = 2 → z = p := by
  obtain ⟨s⟩ := Split.exists_of_saturated ground_size (by decide) hC hpq hs
  intro z hz hsat
  by_contra hzp
  exact split_no_second s hC hb z hzp hz hsat

private def reverseSides (s : Split C p q 29) : Split C p q 29 where
  left := s.right
  right := s.left
  distinct := s.distinct.symm
  left_mem := s.right_mem
  right_mem := s.left_mem
  left_card := s.right_card
  right_card := s.left_card
  endpoints := s.endpoints
  star_eq := s.star_eq.trans (pair_comm _ _)
  union_eq := (union_comm _ _).trans s.union_eq
  inter_eq := (inter_comm _ _).trans s.inter_eq

/-- A second saturated pair cannot be wholly in one residual side. -/
private theorem no_internal_left (s : Split C p q 29)
    (hC : IsCover C 29 3) (hb : C.card ≤ 13) {x y : Point}
    (hx : x ∈ s.X) (hy : y ∈ s.X) (hxy : x ≠ y) :
    degree (star C x) y ≠ 2 := by
  intro hsat
  obtain ⟨E,hEC,_,hu,hi⟩ := SaturatedMatching.saturated_partner_of_mem
    (k := 29) ground_size (by decide) hC hxy hsat s.left_mem
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  have hE : E = s.Y ∪ {x,y} := by
    rw [other_block_eq_complement hu hi,
      saturated_residual_complement s.union_eq s.inter_eq]
    rfl
  have hxp : x ≠ p := by intro he; subst x; exact (mem_sdiff.mp hx).2 (by simp)
  have hxq : x ≠ q := by intro he; subst x; exact (mem_sdiff.mp hx).2 (by simp)
  have hyp : y ≠ p := by intro he; subst y; exact (mem_sdiff.mp hy).2 (by simp)
  have hyq : y ≠ q := by intro he; subst y; exact (mem_sdiff.mp hy).2 (by simp)
  have hEN : E ∈ s.N := by
    apply mem_neitherBlocks.mpr
    refine ⟨hEC,?_,?_⟩
    · rw [hE]; simp [Split.Y,hxp.symm,hyp.symm]
    · rw [hE]; simp [Split.Y,hxq.symm,hyq.symm]
  have hleft : s.X ∩ E = {x,y} := by
    rw [hE,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp s.geometry.1]
    simp only [empty_union]
    exact inter_eq_right.mpr (by simp [insert_subset_iff,hx,hy])
  have hright : s.Y ∩ E = s.Y := by
    rw [hE]
    exact inter_eq_left.mpr subset_union_left
  have hw : s.weight E = 54 := by
    rw [Split.weight,hleft,hright,card_pair hxy,s.geometry.2.2.1]
  have hl := s.loss_at hC hEC
  rw [s.cap_N hEN,hw] at hl
  norm_num [capacity] at hl
  have hh := (refined_loss s hC hb).2.1
  omega

/-- Every other saturated pair crosses the actual residual partition. -/
private theorem separates (s : Split C p q 29)
    (hC : IsCover C 29 3) (hb : C.card ≤ 13) {x y : Point}
    (hx : x ≠ p ∧ x ≠ q) (hy : y ≠ p ∧ y ≠ q)
    (hxy : x ≠ y) (hsat : degree (star C x) y = 2) :
    (x ∈ s.X ∧ y ∈ s.Y) ∨ (x ∈ s.Y ∧ y ∈ s.X) := by
  have hxU : x ∈ s.X ∪ s.Y := by rw [s.geometry.2.2.2]; simp [hx]
  have hyU : y ∈ s.X ∪ s.Y := by rw [s.geometry.2.2.2]; simp [hy]
  rcases mem_union.mp hxU with hxX | hxY <;> rcases mem_union.mp hyU with hyX | hyY
  · exact (no_internal_left s hC hb hxX hyX hxy hsat).elim
  · exact Or.inl ⟨hxX,hyY⟩
  · exact Or.inr ⟨hxY,hyX⟩
  · exact (no_internal_left (reverseSides s) hC hb hxY hyY hxy hsat).elim

/-- Two distinct saturated pairs cannot share any supporting block.
The hypotheses retain all four endpoint identities. -/
private theorem no_shared_support (s : Split C p q 29)
    (hC : IsCover C 29 3) (hb : C.card ≤ 13) {x y : Point}
    (hx : x ≠ p ∧ x ≠ q) (hy : y ≠ p ∧ y ≠ q)
    (hxy : x ≠ y) (hsat : degree (star C x) y = 2)
    {A : Finset Point} (hA : A ∈ C) (hpA : p ∈ A) (hqA : q ∈ A) :
    ¬ (x ∈ A ∧ y ∈ A) := by
  have ha : A ∈ star (star C p) q := by simp [CoveringDesigns.star,hA,hpA,hqA]
  rw [s.star_eq] at ha
  intro hboth
  rcases separates s hC hb hx hy hxy hsat with ⟨hxX,hyY⟩ | ⟨hxY,hyX⟩
  · rcases mem_insert.mp ha with he | he
    · subst A
      exact residual_not_mem_other (B := s.right) (D := s.left)
        (by simpa [inter_comm] using s.inter_eq) hyY hboth.2
    · have he := mem_singleton.mp he
      subst A
      exact residual_not_mem_other s.inter_eq hxX hboth.1
  · rcases mem_insert.mp ha with he | he
    · subst A
      exact residual_not_mem_other (B := s.right) (D := s.left)
        (by simpa [inter_comm] using s.inter_eq) hxY hboth.1
    · have he := mem_singleton.mp he
      subst A
      exact residual_not_mem_other s.inter_eq hyX hboth.2

/-- Different saturated cross-pairs have four distinct endpoints.
This uses global matching, not injectivity of a block assignment. -/
private theorem cross_disjoint (s : Split C p q 29)
    (hC : IsCover C 29 3) (hb : C.card ≤ 13) {z w : Point × Point}
    (hz : z ∈ s.crosses) (hw : w ∈ s.crosses) (hzw : z ≠ w) :
    (w.1 ≠ z.1 ∧ w.1 ≠ z.2) ∧ (w.2 ≠ z.1 ∧ w.2 ≠ z.2) := by
  obtain ⟨hzP,hzs⟩ := mem_filter.mp hz
  obtain ⟨hwP,hws⟩ := mem_filter.mp hw
  obtain ⟨hzX,hzY⟩ := mem_product.mp hzP
  obtain ⟨hwX,hwY⟩ := mem_product.mp hwP
  have hsep (x y : Point) (hx : x ∈ s.X) (hy : y ∈ s.Y) : x ≠ y := by
    intro he; exact disjoint_left.mp s.geometry.1 hx (he.symm ▸ hy)
  have hzneq := hsep z.1 z.2 hzX hzY
  have hwneq := hsep w.1 w.2 hwX hwY
  refine ⟨⟨?_,hsep _ _ hwX hzY⟩,⟨(hsep _ _ hzX hwY).symm,?_⟩⟩
  · intro he
    have hzrev : degree (star C z.2) z.1 = 2 := by rwa [pair_degree_comm]
    have hwrev : degree (star C z.1) w.2 = 2 := by simpa only [he] using hws
    have hh := saturated_matching hC hb hzneq.symm hzrev w.2
      (by simpa only [he] using hwneq.symm) hwrev
    exact hzw (Prod.ext he.symm hh.symm)
  · intro he
    have hwrev : degree (star C z.2) w.1 = 2 := by
      rw [pair_degree_comm]
      simpa only [he] using hws
    have hh := saturated_matching hC hb hzneq hzs w.1
      (by simpa only [he] using hwneq) hwrev
    exact hzw (Prod.ext hh.symm he.symm)

/-- Only after global separation is established does the first coordinate
of the actual block assignment become injective. -/
private theorem cross_card_le_first (s : Split C p q 29)
    (hC : IsCover C 29 3) (hb : C.card ≤ 13) : s.crosses.card ≤ s.P.card := by
  obtain ⟨f,hf,_⟩ := s.assignment ground_size (by decide) hC
  have hinj : Set.InjOn (fun z => (f z).1) s.crosses := by
    intro z hz w hw he
    change (f z).1 = (f w).1 at he
    by_contra hzw
    obtain ⟨hx,hy⟩ := cross_disjoint s hC hb hz hw hzw
    have hzP := mem_product.mp (mem_filter.mp hz).1
    have hwP := mem_product.mp (mem_filter.mp hw).1
    have hzneq : z.1 ≠ z.2 := by
      intro he
      exact disjoint_left.mp s.geometry.1 hzP.1 (he.symm ▸ hzP.2)
    have hwneq : w.1 ≠ w.2 := by
      intro he
      exact disjoint_left.mp s.geometry.1 hwP.1 (he.symm ▸ hwP.2)
    obtain ⟨sz⟩ := Split.exists_of_saturated (k := 29) ground_size
      (by decide) hC hzneq (mem_filter.mp hz).2
    have hzA : z.1 ∈ (f z).1 ∧ z.2 ∈ (f z).1 := by
      constructor <;> apply inter_subset_left <;> rw [(hf z hz).2.2] <;> simp
    have hwA : w.1 ∈ (f z).1 ∧ w.2 ∈ (f z).1 := by
      rw [he]
      constructor <;> apply inter_subset_left <;> rw [(hf w hw).2.2] <;> simp
    exact no_shared_support sz hC hb hx hy hwneq (mem_filter.mp hw).2
      (mem_onlyBlocks.mp (hf z hz).1).1 hzA.1 hzA.2 hwA
  exact card_le_card_of_injOn (fun z => (f z).1) (fun z hz => (hf z hz).1) hinj

private theorem cross_card_le_four (s : Split C p q 29)
    (hC : IsCover C 29 3) (hb : C.card ≤ 13) : s.crosses.card ≤ 4 := by
  have h₁ := cross_card_le_first s hC hb
  have h₂ := cross_card_le_first s.swap hC hb
  simp only [Split.swap_crosses, Split.swap_P] at h₂
  rcases (refined_loss s hC hb).2.2 with h | h | h <;> omega

private theorem split_loss_bound (s : Split C p q 29) (hC : IsCover C 29 3) (hb : C.card ≤ 13) :
    s.N.card ≤ 3 ∧ s.loss ≤ 15 := by
  obtain ⟨hN, _, hcases⟩ := refined_loss s hC hb
  have he := s.exact_budget ground_size (by decide) hC
  have hp := s.parts
  have hc := cross_card_le_four s hC hb
  norm_num [capacity] at he
  refine ⟨hN, ?_⟩
  rcases hcases with h | h | h <;> rw [h.1, h.2] at hp he <;> omega

private theorem endpoint_loss (a : ℤ) : 4 * (a-16) + 4 ≤ 196 - (28-a)*a := by
  nlinarith [sq_nonneg (a-16)]

private theorem neither_loss (a : ℤ) : 4 * (a-16) + 4 ≤ 210 - (29-a)*a + 2 := by
  suffices 0 ≤ (a-16)*(a-17) by nlinarith
  by_cases h : a ≤ 16
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem opposite_sum (C : Family Point) (z : Point) (Y : Block) :
    (∑ y ∈ Y, degree (star C z) y) = ∑ A ∈ star C z, (Y ∩ A).card := by
  simp only [degree, CoveringDesigns.star, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  split_ifs with hz
  · simp [← sum_filter, filter_mem_eq_inter]
  · simp

private theorem trace_card (s : Split C p q 29) (A : Block) :
    (s.X ∩ A).card + (s.Y ∩ A).card + (A ∩ {p,q}).card = A.card := by
  have hd : Disjoint (s.X ∩ A) (s.Y ∩ A) :=
    s.geometry.1.mono inter_subset_left inter_subset_left
  rw [← card_union_of_disjoint hd, ← union_inter_distrib_right, s.geometry.2.2.2]
  have he : ((univ \ {p,q}) ∩ A) = A \ {p,q} := by ext x; simp [and_comm]
  rw [he, card_sdiff_add_card_inter]

private theorem residual_bound (s : Split C p q 29) (hC : IsCover C 29 3) (hb : C.card ≤ 13)
    {z : Point} (hz : z ∈ s.X) (hdeg : degree C z = 6)
    (hno : ∀ y, z ≠ y → degree (star C z) y ≠ 2) : False := by
  classical
  obtain ⟨hN, hD⟩ := split_loss_bound s hC hb
  let U := (star C z).erase s.left
  have hleft : s.left ∈ star C z := mem_filter.mpr ⟨s.left_mem, (mem_sdiff.mp hz).1⟩
  have hright : s.right ∉ star C z := fun hr =>
    residual_not_mem_other s.inter_eq hz (mem_filter.mp hr).2
  have hU : U.card = 5 := by
    dsimp only [U]
    rw [card_erase_of_mem hleft]
    change degree C z - 1 = 5
    omega
  have hUC : U ⊆ C := fun A hA => (mem_filter.mp (mem_erase.mp hA).2).1
  have hcross : 81 ≤ ∑ y ∈ s.Y, degree (star C z) y := by
    have hpoint (y : Point) (hy : y ∈ s.Y) : 3 ≤ degree (star C z) y := by
      have hzy : z ≠ y := fun he => disjoint_left.mp s.geometry.1 hz (he.symm ▸ hy)
      have h := pair_ge_two ground_size (by decide) hC hzy
      have hn := hno y hzy
      omega
    calc
      81 = ∑ _y ∈ s.Y, (3 : ℕ) := by simp [s.geometry.2.2.1]
      _ ≤ _ := sum_le_sum hpoint
  rw [opposite_sum] at hcross
  have hleft_zero : (s.Y ∩ s.left).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_iff_forall_not_mem.mpr
    intro y hy
    exact residual_not_mem_other (B := s.right) (D := s.left)
      (by simpa [inter_comm] using s.inter_eq) (mem_inter.mp hy).1 (mem_inter.mp hy).2
  have hcrossU : 81 ≤ ∑ A ∈ U, (s.Y ∩ A).card := by
    have h := sum_erase_add (star C z) (fun A => (s.Y ∩ A).card) hleft
    dsimp only at h
    rw [hleft_zero, add_zero] at h
    simpa [U, h] using hcross
  have hpiece (A : Block) (hA : A ∈ U) :
      4 * ((↑(s.Y ∩ A).card : ℤ) - 16) + 4 ≤
        ↑(s.cap A - s.weight A) + if A ∈ s.N then 2 else 0 := by
    have hAC := hUC hA
    have hsz := hC.1 A hAC
    have htr := trace_card s A
    have hwc := s.capacity_bound hC A hAC
    have hnothoth : ¬ (p ∈ A ∧ q ∈ A) := by
      intro h
      have hmem : A ∈ star (star C p) q := by simp [CoveringDesigns.star,hAC,h.1,h.2]
      rw [s.star_eq] at hmem
      rcases mem_insert.mp hmem with he | he
      · exact (mem_erase.mp hA).1 he
      · exact hright ((mem_singleton.mp he) ▸ (mem_erase.mp hA).2)
    by_cases hp : p ∈ A <;> by_cases hq : q ∈ A
    · exact (hnothoth ⟨hp,hq⟩).elim
    · have hinter : A ∩ {p,q} = {p} := by ext x; simp [hp,hq]
      have hc : s.cap A = 196 := by norm_num [Split.cap, capacity, hp, hq]
      have hN' : A ∉ s.N := fun hm => (mem_neitherBlocks.mp hm).2.1 hp
      rw [hinter, card_singleton, hsz] at htr
      rw [if_neg hN', add_zero, Nat.cast_sub hwc, hc, Split.weight, Nat.cast_mul]
      have htr' : (↑(s.X ∩ A).card : ℤ) = 28 - ↑(s.Y ∩ A).card := by omega
      rw [htr']
      simpa [mul_comm] using endpoint_loss (↑(s.Y ∩ A).card)
    · have hinter : A ∩ {p,q} = {q} := by ext x; simp [hp,hq]
      have hc : s.cap A = 196 := by norm_num [Split.cap, capacity, hp, hq]
      have hN' : A ∉ s.N := fun hm => (mem_neitherBlocks.mp hm).2.2 hq
      rw [hinter, card_singleton, hsz] at htr
      rw [if_neg hN', add_zero, Nat.cast_sub hwc, hc, Split.weight, Nat.cast_mul]
      have htr' : (↑(s.X ∩ A).card : ℤ) = 28 - ↑(s.Y ∩ A).card := by omega
      rw [htr']
      simpa [mul_comm] using endpoint_loss (↑(s.Y ∩ A).card)
    · have hinter : A ∩ {p,q} = ∅ := by ext x; simp [hp,hq]
      have hc : s.cap A = 210 := by norm_num [Split.cap, capacity, hp, hq]
      have hN' : A ∈ s.N := mem_neitherBlocks.mpr ⟨hAC,hp,hq⟩
      rw [hinter, card_empty, hsz] at htr
      rw [if_pos hN', Nat.cast_sub hwc, hc, Split.weight, Nat.cast_mul]
      have htr' : (↑(s.X ∩ A).card : ℤ) = 29 - ↑(s.Y ∩ A).card := by omega
      rw [htr']
      simpa [mul_comm] using neither_loss (↑(s.Y ∩ A).card)
  have hlossU : (∑ A ∈ U, (s.cap A - s.weight A)) ≤ s.loss :=
    sum_le_sum_of_subset_of_nonneg hUC (fun _ _ _ => Nat.zero_le _)
  have hNU : #{A ∈ U | A ∈ s.N} ≤ 3 :=
    (card_le_card (fun A hA => (mem_filter.mp hA).2 : U.filter (· ∈ s.N) ⊆ s.N)).trans hN
  have hflag : (∑ A ∈ U, if A ∈ s.N then (2 : ℤ) else 0) = 2 * (↑(#{A ∈ U | A ∈ s.N}) : ℤ) := by
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hh := sum_le_sum hpiece
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const] at hh
  rw [hflag, hU] at hh
  have hcrossZ : (81 : ℤ) ≤ ∑ A ∈ U, (↑(s.Y ∩ A).card : ℤ) := by exact_mod_cast hcrossU
  have hlossZ : (∑ A ∈ U, (↑(s.cap A - s.weight A) : ℤ)) ≤ 15 :=
    by exact_mod_cast hlossU.trans hD
  have hNZ : (↑(#{A ∈ U | A ∈ s.N}) : ℤ) ≤ 3 := by exact_mod_cast hNU
  norm_num [nsmul_eq_mul] at hh
  omega

theorem no_saturation (hC : IsCover C 29 3) (hb : C.card ≤ 13) (hpq : p ≠ q) :
    degree (star C p) q ≠ 2 := by
  classical
  intro hs
  obtain ⟨s⟩ := Split.exists_of_saturated ground_size (by decide) hC hpq hs
  have hdeg := degree_ge_six ground_size (by decide : 9 ≤ 29) hC
  have hlow := minimum_points_bound hC.1 hdeg
  change 56 * (6 + 1) ≤ 29 * C.card + (minimumPoints C 6).card at hlow
  let W := ({p,q} : Finset Point) ∪ (s.crosses.image Prod.fst ∪ s.crosses.image Prod.snd)
  have hW : W.card ≤ 10 := by
    have h₁ := card_union_le ({p,q} : Finset Point)
      (s.crosses.image Prod.fst ∪ s.crosses.image Prod.snd)
    have h₂ := card_union_le (s.crosses.image Prod.fst) (s.crosses.image Prod.snd)
    have h₃ := card_image_le (s := s.crosses) (f := Prod.fst)
    have h₄ := card_image_le (s := s.crosses) (f := Prod.snd)
    have hc := cross_card_le_four s hC hb
    rw [card_pair hpq] at h₁
    dsimp only [W]
    omega
  have hz : ∃ z ∈ minimumPoints C 6, z ∉ W := by
    by_contra! hn
    have hh := (card_le_card hn).trans hW
    omega
  obtain ⟨z, hzlow, hzW⟩ := hz
  have hznot : z ∉ ({p,q} : Finset Point) := fun h => hzW (mem_union.mpr (Or.inl h))
  have hzneq : z ≠ p ∧ z ≠ q := by simpa using hznot
  have hdz := (mem_filter.mp hzlow).2
  have hnosat : ∀ y, z ≠ y → degree (star C z) y ≠ 2 := by
    intro y hzy hy
    by_cases hyp : y = p
    · subst y
      exact split_no_second s.swap hC hb z hzneq.2 hzneq.1 (by rwa [pair_degree_comm])
    by_cases hyq : y = q
    · subst y
      exact split_no_second s hC hb z hzneq.1 hzneq.2 (by rwa [pair_degree_comm])
    rcases separates s hC hb hzneq ⟨hyp,hyq⟩ hzy hy with ⟨hzX,hyY⟩ | ⟨hzY,hyX⟩
    · apply hzW
      exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_image.mpr
        ⟨(z,y), mem_filter.mpr ⟨mem_product.mpr ⟨hzX,hyY⟩,hy⟩, rfl⟩))))
    · apply hzW
      exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_image.mpr
        ⟨(y,z), mem_filter.mpr ⟨mem_product.mpr ⟨hyX,hzY⟩, by rwa [pair_degree_comm]⟩, rfl⟩))))
  have hzxy : z ∈ s.X ∪ s.Y := by rw [s.geometry.2.2.2]; exact mem_sdiff.mpr ⟨mem_univ _,hznot⟩
  rcases mem_union.mp hzxy with hzX | hzY
  · exact residual_bound s hC hb hzX hdz hnosat
  · exact residual_bound (reverseSides s) hC hb hzY hdz hnosat

theorem covering_pair_floor (hC : IsCover C 29 3) (hb : C.card ≤ 13) (hpq : p ≠ q) :
    3 ≤ degree (star C p) q := by
  have h2 := pair_ge_two ground_size (by decide) hC hpq
  have hno := no_saturation hC hb hpq
  omega

end Cover56
