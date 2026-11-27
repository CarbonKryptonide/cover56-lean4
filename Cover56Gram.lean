import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.Star
import Mathlib.Tactic

set_option maxRecDepth 2500
set_option maxHeartbeats 1000000

namespace Cover56

open Matrix Finset

noncomputable def corankFourDegree (i : Fin 13) : ℝ := if i.val < 9 then 6 else 7
private noncomputable def weights (i : Fin 13) : ℝ := if i.val < 9 then 1/13 else 4/13
noncomputable def corankFourBase : Matrix (Fin 13) (Fin 13) ℝ := Matrix.of fun _ _ => 3

private theorem corankFourBase_psd : corankFourBase.PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp [corankFourBase]
  · intro x
    simp only [star_trivial, mulVec, dotProduct, corankFourBase, Matrix.of_apply, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    nlinarith [sq_nonneg (∑ i, x i)]

/-- The nine low rows and the four regular rows cannot have the specified Gram matrix. -/
theorem no_corank_four_gram (R : Matrix (Fin 13) (Fin 13) ℝ)
    (hdegree : R *ᵥ (1 : Fin 13 → ℝ) = corankFourDegree)
    (hgram : R * Rᵀ = (diagonal fun i => corankFourDegree i - 3) + corankFourBase) : False := by
  have hpositive : (R * Rᵀ).PosDef := by
    rw [hgram]
    apply Matrix.PosDef.add_posSemidef _ corankFourBase_psd
    refine ⟨Matrix.isHermitian_diagonal _, ?_⟩
    intro x hx
    simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
    have hs (i : Fin 13) : 0 < corankFourDegree i - 3 := by
      simp only [corankFourDegree]
      split_ifs <;> norm_num
    have he (i : Fin 13) : x i * ((corankFourDegree i - 3) * x i) = (corankFourDegree i - 3) * (x i)^2 := by ring
    simp_rw [he]
    apply Finset.sum_pos'
    · intro i hi
      exact mul_nonneg (hs i).le (sq_nonneg _)
    · have hne : ∃ i, x i ≠ 0 := by
        by_contra! hn
        exact hx (funext hn)
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, mem_univ _, mul_pos (hs i) (sq_pos_of_ne_zero hi)⟩
  have hgram_inj : Function.Injective (R * Rᵀ).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    change (R * Rᵀ) *ᵥ v = 0 at hv
    by_contra hne
    have h := hpositive.2 v hne
    simp [hv] at h
  have hR_surj : Function.Surjective R.mulVecLin := by
    intro v
    obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hgram_inj v
    refine ⟨Rᵀ *ᵥ w, ?_⟩
    change R *ᵥ (Rᵀ *ᵥ w) = v
    rw [mulVec_mulVec]
    exact hw
  have hR_inj := LinearMap.injective_iff_surjective.mpr hR_surj
  have hlo : (univ.filter fun i : Fin 13 => i.val < 9).card = 9 := by decide
  have hhi : (univ.filter fun i : Fin 13 => 9 ≤ i.val).card = 4 := by decide
  have hsum : (∑ i, weights i) = 25 / 13 := by
    norm_num [weights, Finset.sum_ite, hlo, hhi]
  have hsol : (R * Rᵀ) *ᵥ weights = corankFourDegree := by
    rw [hgram, add_mulVec]
    funext i
    have htri : (corankFourBase *ᵥ weights) i = 3 * (25 / 13) := by
      simp only [corankFourBase, mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum, hsum]
    change (diagonal (fun i => corankFourDegree i - 3) *ᵥ weights) i + (corankFourBase *ᵥ weights) i = corankFourDegree i
    rw [Matrix.mulVec_diagonal, htri]
    simp only [corankFourDegree, weights]
    split_ifs <;> norm_num
  have hvec : Rᵀ *ᵥ weights = (1 : Fin 13 → ℝ) := by
    apply hR_inj
    change R *ᵥ (Rᵀ *ᵥ weights) = R *ᵥ (1 : Fin 13 → ℝ)
    rw [mulVec_mulVec, hsol, hdegree]
  have hnorm : corankFourDegree ⬝ᵥ weights = 13 := by
    rw [← hdegree, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hvec]
    simp [dotProduct]
  have hnorm' : corankFourDegree ⬝ᵥ weights = 166 / 13 := by
    have hprod (i : Fin 13) : corankFourDegree i * weights i = if i.val < 9 then 6/13 else 28/13 := by
      simp only [corankFourDegree, weights]
      split_ifs <;> norm_num
    simp only [dotProduct, hprod]
    norm_num [Finset.sum_ite, hlo, hhi]
  rw [hnorm'] at hnorm
  norm_num at hnorm

end Cover56
