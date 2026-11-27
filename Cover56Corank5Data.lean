import Cover56Low
import Mathlib.Tactic

namespace Cover56

open Finset Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence

noncomputable def positiveLows (B : Blocks) : Finset (LowSix B) :=
  univ.filter (fun x => 0 < deficit B 6 3 x)

theorem low_weighted_sum (B : Blocks) (h : CoverData B)
    (ht :
      ∀ x : LowSix B, deficit B 6 3 x = 0 →
        ∃ y : LowSix B, y ≠ x ∧ lowRow B y = lowRow B x ∧
          ∀ z : LowSix B, lowRow B z = lowRow B x → z = x ∨ z = y)
    (hd : ∀ x : LowSix B, deficit B 6 3 x = 0 ∨ deficit B 6 3 x = 3)
    (w : (Fin 13 → ℝ) → ℝ) :
    (∑ x : LowSix B, w (lowRow B x)) + (∑ x ∈ positiveLows B, w (lowRow B x)) =
      2 * ∑ r ∈ lowSupports B, w r := by
  classical
  have hu (x : LowSix B) (_ : x ∈ (univ : Finset (LowSix B))) : lowRow B x ∈ lowSupports B :=
    mem_image_of_mem _ (mem_univ x)
  have hp (x : LowSix B) (_ : x ∈ positiveLows B) : lowRow B x ∈ lowSupports B :=
    hu x (mem_univ x)
  rw [← sum_fiberwise_of_maps_to hu (fun x => w (lowRow B x)),
    ← sum_fiberwise_of_maps_to hp (fun x => w (lowRow B x)), ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro r hr
  obtain ⟨x,_,rfl⟩ := mem_image.mp hr
  let A := (univ : Finset (LowSix B)).filter fun y => lowRow B y = lowRow B x
  let P := (positiveLows B).filter fun y => lowRow B y = lowRow B x
  have hA : A.card = if deficit B 6 3 x = 0 then 2 else 1 := low_fibre_card B x ht (hd x) h
  have hPsub : P ⊆ A := fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩
  have hc : A.card + P.card = 2 := by
    by_cases hx : deficit B 6 3 x = 0
    · rw [if_pos hx] at hA
      have he : P = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro y hy
        have hyx := (mem_filter.mp hy).2
        have hypos : 0 < deficit B 6 3 y :=
          (mem_filter.mp (mem_filter.mp hy).1).2
        have hAy := low_fibre_card B y ht (hd y) h
        rw [hyx,if_neg (by omega)] at hAy
        change A.card = 1 at hAy
        exact (by omega : False)
      rw [he, card_empty, add_zero]
      exact hA
    · rw [if_neg hx] at hA
      have hxP : x ∈ P := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ x, by omega⟩,rfl⟩
      have hp1 := card_pos.mpr ⟨x,hxP⟩
      have hp2 := card_le_card hPsub
      omega
  have hAs : (∑ y ∈ A, w (lowRow B y)) = A.card * w (lowRow B x) := by
    rw [sum_congr rfl (g := fun _ => w (lowRow B x))
      (fun y hy => congrArg w (mem_filter.mp hy).2)]
    simp only [sum_const, nsmul_eq_mul]
    rfl
  have hPs : (∑ y ∈ P, w (lowRow B y)) = P.card * w (lowRow B x) := by
    rw [sum_congr rfl (g := fun _ => w (lowRow B x))
      (fun y hy => congrArg w (mem_filter.mp hy).2)]
    simp only [sum_const, nsmul_eq_mul]
    rfl
  change (∑ y ∈ A, w (lowRow B y)) + (∑ y ∈ P, w (lowRow B y)) = _
  rw [hAs,hPs,← add_mul,← Nat.cast_add,hc]
  norm_num

theorem total_column (B : Blocks) (h : CoverData B) (i : Fin 13) :
    (∑ x : Pt, row B x i) = 29 := by
  simp only [AffineCapacity.row,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : (univ.filter fun x : Pt => x ∈ B i) = B i := by ext x; simp
  rw [he,h.size i]
  norm_num

theorem row_on_column (B : Blocks) (D : Finset Pt) (i : Fin 13) :
    (∑ x ∈ D, row B x i) = ((D.filter fun x => x ∈ B i).card : ℝ) := by
  simp only [AffineCapacity.row, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem zero_deficit_pair (B : Blocks) (h : CoverData B) (x : LowSix B)
    (hz : deficit B 6 3 x = 0) {y : Pt} (hy : y ∈ highPoints B 6) :
    indexedSubsetDegree B {x.val,y} = 3 := by
  have hxy := low_ne_high B 6 x hy
  have he : excess B 3 x.val y ≤ deficit B 6 3 x :=
    single_le_sum (fun _ _ => Nat.zero_le _) hy
  simp [excess,hxy,hz] at he
  have hp := h.pair _ _ hxy
  omega

theorem normal_row_bound (B : Blocks) (h : CoverData B) (a : ↥(regular B)) :
    (∑ b : ↥(regular B), (row B a.val ⬝ᵥ row B b.val - 3)) ≤ 35 := by
  classical
  let e (y : Pt) : ℝ := (indexedSubsetDegree B {a.val,y} : ℝ) - 3
  have hnonneg (y : Pt) : 0 ≤ e y := by
    dsimp [e]
    by_cases he : a.val = y
    · rw [← he,BoundaryIncidence.pair_self,regular_degree B 6 3 a.property]
      norm_num
    · have hp : (3 : ℝ) ≤ (indexedSubsetDegree B {a.val,y} : ℝ) := by
        exact_mod_cast h.pair _ _ he
      linarith
  have hsum : (∑ y : Pt, e y) = 35 := by
    have hh := BoundaryRank.indexed_pair_sum_of_uniform B h.size a.val
    rw [regular_degree B 6 3 a.property] at hh
    have hn : (∑ y : Pt, (indexedSubsetDegree B {a.val,y} : ℝ)) = 203 := by
      exact_mod_cast hh
    dsimp only [e]
    rw [sum_sub_distrib, hn]
    norm_num [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  simp only [dotProduct, row_dot]
  change (∑ y : ↥(regular B), e y.val) ≤ 35
  rw [sum_coe_sort (regular B) e]
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ (regular B))
    (fun y _ _ => hnonneg y)
  exact hh.trans_eq hsum

end Cover56
