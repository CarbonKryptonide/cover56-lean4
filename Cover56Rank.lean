import Cover56Saturation
import CoveringDesigns.BoundaryRank.IndexedCounting
import CoveringDesigns.BoundaryRank.SupportDimension
import CoveringDesigns.AffineCapacity.Boundary
import Mathlib.Tactic

namespace Cover56

open Finset Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence
open CoveringDesigns.BoundaryRank CoveringDesigns.SupportDimension

abbrev Pt := Fin 56
abbrev Blocks := Fin 13 → Finset Pt

def TripleCover (B : ι → Finset Pt) : Prop :=
  ∀ a b c : Pt, ∃ i, a ∈ B i ∧ b ∈ B i ∧ c ∈ B i

theorem covers_finsets (B : ι → Finset Pt) (h : TripleCover B) :
    ∀ U : Finset Pt, U.card = 3 → ∃ i, U ⊆ B i := by
  intro U hu
  obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp hu
  obtain ⟨i,hi⟩ := h a b c
  exact ⟨i, by simpa only [insert_subset_iff,singleton_subset_iff] using hi⟩

private theorem counts_image {ι : Type*} [Fintype ι]
    (B : ι → Finset Pt) (hB : Function.Injective B)
    (p : Finset Pt → Prop) [DecidablePred p] :
    (univ.filter fun i => p (B i)).card = ((univ.image B).filter p).card := by
  classical
  rw [← card_image_of_injective _ hB]
  congr 1
  ext A
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,hi⟩
  · rintro ⟨⟨i,rfl⟩,hi⟩
    exact ⟨i,hi,rfl⟩

theorem degree_image {ι : Type*} [Fintype ι]
    (B : ι → Finset Pt) (hB : Function.Injective B) (x : Pt) :
    indexedDegree B x = degree (univ.image B) x :=
  counts_image B hB (x ∈ ·)

theorem pair_image {ι : Type*} [Fintype ι]
    (B : ι → Finset Pt) (hB : Function.Injective B) (x y : Pt) :
    indexedSubsetDegree B {x,y} = degree (star (univ.image B) x) y := by
  unfold indexedSubsetDegree
  rw [counts_image B hB]
  simp only [degree, CoveringDesigns.star, filter_filter]
  congr 1
  ext A
  simp only [mem_filter,insert_subset_iff,singleton_subset_iff,and_comm]

theorem boundary_value : (6 : ℝ) * ((29 : ℕ) - 1) -
    3 * ((Fintype.card Pt : ℝ) - 1) = 6 - 3 := by norm_num

theorem small_family_impossible (C : Family Pt) (hC : IsCover C 29 3) (hCcard : C.card ≤ 12) :
    False := by
  classical
  let B : ↥C → Finset Pt := Subtype.val
  have hfam : univ.image B = C := by
    ext A
    simp [B]
  have hb : Fintype.card ↥C = C.card := Fintype.card_coe C
  have hsz (i) : (B i).card = 29 := hC.1 _ i.property
  have hde (x : Pt) : 6 ≤ indexedDegree B x := by
    rw [degree_image B Subtype.val_injective, hfam]
    exact CoveringDesigns.TwoKMinusTwo.degree_ge_six (by decide) (by decide) hC x
  have hp (x y : Pt) (hxy : x ≠ y) : 3 ≤ indexedSubsetDegree B {x,y} := by
    rw [pair_image B Subtype.val_injective, hfam]
    exact covering_pair_floor hC (by omega) hxy
  have hs := Finset.sum_le_sum (s := (univ : Finset Pt)) (fun x _ => hde x)
  rw [BoundaryIncidence.degree_sum B hsz] at hs
  norm_num at hs
  have he : Fintype.card ↥C = 12 := by omega
  have hcenter : (6 : ℝ)^2 ≤ (Fintype.card ↥C : ℝ) * 3 := by rw [he]; norm_num
  have hpos : 0 < Fintype.card ↥C := by omega
  obtain ⟨_,_,_,hbudget⟩ := completion B hpos (by decide : 3 < 6) hsz hp boundary_value hcenter
  have hcount := degree_balance B hsz hde
  have hr := (incidence B 6).rank_le_card_width
  rw [he] at hcount hr
  norm_num at hcount
  omega

structure CoverData (B : Blocks) : Prop where
  size : ∀ i, (B i).card = 29
  covers : ∀ U : Finset Pt, U.card = 3 → ∃ i, U ⊆ B i
  inj : Function.Injective B
  degree : ∀ x, 6 ≤ indexedDegree B x
  pair : ∀ x y, x ≠ y → 3 ≤ indexedSubsetDegree B {x,y}

theorem cover_data (B : Blocks) (hsz : ∀ i, (B i).card = 29) (hc : TripleCover B) :
    CoverData B := by
  classical
  let C : Family Pt := univ.image B
  have hc' := covers_finsets B hc
  have hC : IsCover C 29 3 := by
    constructor
    · intro A hA
      obtain ⟨i,_,rfl⟩ := mem_image.mp hA
      exact hsz i
    · intro U hU
      obtain ⟨i,hi⟩ := hc' U hU
      exact ⟨B i, mem_image_of_mem _ (mem_univ _), hi⟩
  have hcard : C.card ≤ 13 := by simpa [C] using card_image_le (s := (univ : Finset (Fin 13))) (f := B)
  have h13 : C.card = 13 := by
    by_contra hne
    exact small_family_impossible C hC (by omega)
  have hinj : Function.Injective B := by
    have he : (univ.image B).card = (univ : Finset (Fin 13)).card := by simpa [C] using h13
    have hi := (card_image_iff.mp he)
    exact fun x y hxy => hi (mem_univ x) (mem_univ y) hxy
  refine ⟨hsz,hc',hinj,?_,?_⟩
  · intro x
    rw [degree_image B hinj]
    exact CoveringDesigns.TwoKMinusTwo.degree_ge_six (by decide) (by decide) hC x
  · intro x y hxy
    rw [pair_image B hinj]
    exact covering_pair_floor hC hcard hxy

noncomputable def corank (B : Blocks) : ℕ := 13 - (incidence B 6).rank

abbrev regular (B : Blocks) := regularPoints B 6 3

theorem regular_mem_high (B : Blocks) : regular B ⊆ highPoints B 6 :=
  fun _ hy => (mem_filter.mp hy).1

theorem regular_fibre_le (B : Blocks) (h : CoverData B)
    (r : Fin 13 → ℝ) (hr : r ∈ (regular B).image (row B)) :
    ((regular B).filter (fun x => row B x = r)).card ≤ 8 := by
  classical
  have hc := indexed_clone_capacity B
    ((regular B).filter (fun x => row B x = r)) h.size
    (by
      obtain ⟨x,hx,he⟩ := mem_image.mp hr
      exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩)
    (fun x hx => regular_degree B 6 3 (mem_filter.mp hx).1)
    (by
      intro x hx y hy i
      have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      rw [← row_eq_one_iff B x i, ← row_eq_one_iff B y i, he])
    h.pair
  norm_num at hc
  omega

theorem regular_bound_from_fibres (B : Blocks) (h : CoverData B) :
    (regular B).card ≤ ((regular B).image (row B)).card * 8 := by
  classical
  have hp := card_eq_sum_card_image (row B) (regular B)
  have hs := sum_le_sum (regular_fibre_le B h)
  simpa only [← hp, sum_const, Nat.nsmul_eq_mul] using hs

theorem regular_dimension (B : Blocks) (h : CoverData B) :
    dimension (row B '' (regular B : Set Pt)) ≤ corank B - 1 := by
  obtain ⟨ht,h1,_,_⟩ := completion B (by decide) (by decide : 3 < 6)
    h.size h.pair boundary_value (by norm_num)
  have hd := family_dimension_le (centered (incidence B 6) 6)
    (by decide) h1 (regular B) (row B) _
    (7 : ℝ) (fun _ hy => regular_centered_image B 6 3 hy) (fun y hy => by
      rw [row_sum, regular_degree B 6 3 hy]
      norm_num)
  norm_num at ht
  simpa only [ht, Fintype.card_fin, corank] using hd

theorem regular_card_lt_high_of_pos (B : Blocks)
    (hp : 0 < positiveCount B 6 3) :
    (regular B).card < (highPoints B 6).card := by
  classical
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_subset_ne).mpr ⟨regular_mem_high B, ?_⟩
  intro he
  unfold positiveCount at hp
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  have hd := (mem_filter.mp hx).2
  have hz : deficit B 6 3 x = 0 := by
    unfold deficit
    apply sum_eq_zero
    intro y hy
    have hyreg : y ∈ regular B := he.symm ▸ hy
    have hxy := (mem_filter.mp hyreg).2.2 x
    simp [excess, hxy]
  omega

theorem regular_card_add_one_of_eta_one (B : Blocks) (h : CoverData B)
    (he : eta B 6 = 1) (hp : positiveCount B 6 3 = 0) :
    (regular B).card + 1 = (highPoints B 6).card := by
  classical
  have hpos (x : Low B 6) : deficit B 6 3 x = 0 := by
    by_contra hn
    have hm : x ∈ univ.filter (fun x : Low B 6 => 0 < deficit B 6 3 x) :=
      mem_filter.mpr ⟨mem_univ _, by omega⟩
    have := card_pos.mpr ⟨x,hm⟩
    unfold positiveCount at hp
    omega
  have hpairs (y) (hy : y ∈ highPoints B 6) (x : Low B 6) :
      indexedSubsetDegree B {x.val,y} = 3 := by
    have hz := hpos x
    unfold deficit at hz
    have hz' := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz y hy
    have hn := low_ne_high B 6 x hy
    have hl := h.pair _ _ hn
    simp only [excess, if_neg hn] at hz'
    omega
  let E := (highPoints B 6).filter (fun y => indexedDegree B y ≠ 7)
  have hEpos : 0 < E.card := by
    by_contra hn
    have h0 : eta B 6 = 0 := by
      unfold eta
      apply sum_eq_zero
      intro y hy
      by_contra hne
      have hm : y ∈ E := mem_filter.mpr ⟨hy, by omega⟩
      exact hn (card_pos.mpr ⟨y,hm⟩)
    omega
  have hEle : E.card ≤ eta B 6 := by
    rw [card_eq_sum_ones]
    calc
      (∑ y ∈ E, 1) ≤ ∑ y ∈ E, (indexedDegree B y - (6+1)) := by
        apply sum_le_sum
        intro y hy
        have hd := high_degree B 6 h.degree (mem_filter.mp hy).1
        have hn := (mem_filter.mp hy).2
        omega
      _ ≤ eta B 6 := sum_le_sum_of_subset (filter_subset _ _)
  have hE : E.card = 1 := by omega
  have hreg : regular B = (highPoints B 6).filter (fun y => indexedDegree B y = 7) := by
    ext y
    simp only [regular,regularPoints,mem_filter]
    exact ⟨fun hy => ⟨hy.1,hy.2.1⟩, fun hy => ⟨hy.1,hy.2,hpairs y hy.1⟩⟩
  rw [hreg, ← hE]
  exact filter_card_add_filter_neg_card_eq_card (fun y => indexedDegree B y = 7)

theorem regular_case_split (B : Blocks) (h : CoverData B) :
    let u := corank B
    let e := eta B 6
    let p := positiveCount B 6 3
    let f := (regular B).card
    (u = 3 ∧ 26 ≤ f ∧ f ≤ 29) ∨
      (u = 4 ∧ e = 0 ∧ p = 3 ∧ f = 32) ∨
      (u = 5 ∧ ((e = 0 ∧ p = 0 ∧ f = 41) ∨
        (e = 0 ∧ p = 1 ∧ 38 ≤ f ∧ f ≤ 40) ∨ (e = 1 ∧ p = 0 ∧ f = 39))) := by
  classical
  dsimp only
  obtain ⟨ht,h1,hu,hb⟩ := completion B (by decide) (by decide : 3 < 6)
    h.size h.pair boundary_value (by norm_num)
  have hdeg := degree_balance B h.size h.degree
  have hr := (incidence B 6).rank_le_card_width
  have hreg := regular_count B (by decide : 3 < 6) h.size h.degree h.pair boundary_value
  have hhigh : (highPoints B 6).card + (lowPoints B 6).card = 56 := by
    rw [highPoints, card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
  have hsub := card_le_card (regular_mem_high B)
  have hd := regular_dimension B h
  have hsv := binary_support_card_le (centered (incidence B 6) 6) (by decide)
    h1 (regular B) (row B) (fun x _ i => row_binary B x i) _ (7 : ℝ)
    (fun _ hy => regular_centered_image B 6 3 hy) (fun y hy => by
      rw [row_sum, regular_degree B 6 3 hy]
      norm_num)
  norm_num at ht
  simp only [ht,Fintype.card_fin] at hsv
  change ((regular B).image (row B)).card ≤ 2 ^ (corank B - 1) at hsv
  have hf := regular_bound_from_fibres B h
  norm_num at hdeg hreg hr hu
  change (highPoints B 6).card ≤ (regular B).card + eta B 6 + 3 * positiveCount B 6 3 at hreg
  change 1 ≤ corank B at hu
  have hbudget : positiveCount B 6 3 + 2 * corank B + eta B 6 ≤ 11 := by
    unfold corank
    omega
  have hule : corank B ≤ 5 := by omega
  rcases (show corank B = 1 ∨ corank B = 2 ∨ corank B = 3 ∨
      corank B = 4 ∨ corank B = 5 by omega) with hu1 | hu2 | hu3 | hu4 | hu5
  · rw [hu1] at hsv
    norm_num at hsv
    omega
  · rw [hu2] at hsv
    norm_num at hsv
    omega
  · have hle : (regular B).card ≤ 29 :=
      card_le_of_dimension_lt B (regular B) (by decide : 1 ≤ 3) (by decide)
        h.covers (fun i => (h.size i).le) (by omega)
    exact Or.inl ⟨hu3,by omega,hle⟩
  · have hle := card_le_max_of_fibres B (regular B) (by decide : 1 ≤ 3) (by decide)
      h.covers (fun i => (h.size i).le) (by omega) (regular_fibre_le B h)
    norm_num at hle
    exact Or.inr (Or.inl ⟨hu4,by omega,by omega,by omega⟩)
  · refine Or.inr (Or.inr ⟨hu5,?_⟩)
    rcases (show (eta B 6 = 0 ∧ positiveCount B 6 3 = 0) ∨
        (eta B 6 = 0 ∧ positiveCount B 6 3 = 1) ∨
        (eta B 6 = 1 ∧ positiveCount B 6 3 = 0) by omega) with h0 | h1 | h2
    · exact Or.inl ⟨h0.1,h0.2,by omega⟩
    · have hlt := regular_card_lt_high_of_pos B (by omega : 0 < positiveCount B 6 3)
      exact Or.inr (Or.inl ⟨h1.1,h1.2,by omega,by omega⟩)
    · have heq := regular_card_add_one_of_eta_one B h h2.1 h2.2
      exact Or.inr (Or.inr ⟨h2.1,h2.2,by omega⟩)

end Cover56

