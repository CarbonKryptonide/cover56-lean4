import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Star
import Mathlib.Tactic

namespace Cover56

open Matrix Finset
open scoped Matrix

variable {n m : Type*} [Fintype n] [Fintype m]

private theorem gram_quadratic (R : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Rᵀ * R) *ᵥ x) = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem trace_gram (R : Matrix m n ℝ) :
    trace (Rᵀ * R) = ∑ i, ∑ j, (R i j)^2 := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, transpose_apply, pow_two]
  exact sum_comm

/-- The Rayleigh quotient of a positive semidefinite matrix is bounded by its trace.
The factorization into a Gram matrix follows from Mathlib's spectral theorem. -/
private theorem psd_trace_bound (B : Matrix n n ℝ) (hB : B.PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ (B *ᵥ x) ≤ B.trace * (x ⬝ᵥ x) := by
  obtain ⟨R, hR⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hB
  have he : Rᴴ = Rᵀ := by ext i j; simp
  rw [he] at hR
  rw [hR, gram_quadratic, trace_gram]
  simp only [dotProduct, ← pow_two]
  rw [sum_mul]
  exact sum_le_sum (fun i _ => sum_mul_sq_le_sq_mul_sq univ (R i) x)

private theorem coordinate_quad [DecidableEq n] (B : Matrix n n ℝ) (i : n) :
    (Pi.single i 1 : n → ℝ) ⬝ᵥ (B *ᵥ Pi.single i 1) = B i i := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- An upper bound on a Gram matrix compressed by an orthogonal projector
and the trace of its complement give an exact lower bound on each diagonal. -/
private theorem projected_diagonal_bounds (P A : Matrix n n ℝ) (d : ℝ)
    (hs : Pᵀ = P) (hP : P * P = P) (hA : A * P = A)
    (hupper : ((35 : ℝ) • P - A).PosSemidef)
    (htrace : ((35 : ℝ) • P - A).trace = d) (i : n) :
    (35 - d) * P i i ≤ A i i ∧ A i i ≤ 35 * P i i := by
  classical
  let B : Matrix n n ℝ := (35 : ℝ) • P - A
  let e : n → ℝ := Pi.single i 1
  let x : n → ℝ := P *ᵥ e
  have hB : B.PosSemidef := hupper
  have hBt : Bᵀ = B := by
    have ht := hB.1
    change Bᴴ = B at ht
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using ht
  have hBP : B * P = B := by
    simp only [B, sub_mul, smul_mul_assoc, hP, hA]
  have hPB : P * B = B := by
    have h := congrArg Matrix.transpose hBP
    simpa only [transpose_mul, hs, hBt] using h
  have hdiag : B i i = 35 * P i i - A i i := by simp [B, Matrix.smul_apply, smul_eq_mul]
  have hq : x ⬝ᵥ x = P i i := by
    change (P *ᵥ e) ⬝ᵥ (P *ᵥ e) = _
    rw [← gram_quadratic, hs, hP]
    exact coordinate_quad P i
  have hBdiag : x ⬝ᵥ (B *ᵥ x) = B i i := by
    change (P *ᵥ e) ⬝ᵥ (B *ᵥ (P *ᵥ e)) = _
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hs,
      mulVec_mulVec, mulVec_mulVec, hPB, hBP, dotProduct_comm]
    exact coordinate_quad B i
  have hRayleigh := psd_trace_bound B hB x
  change B.trace = d at htrace
  rw [htrace, hq, hBdiag, hdiag] at hRayleigh
  have hNonneg := hB.2 e
  rw [star_trivial] at hNonneg
  change 0 ≤ (Pi.single i 1 : n → ℝ) ⬝ᵥ (B *ᵥ Pi.single i 1) at hNonneg
  rw [coordinate_quad, hdiag] at hNonneg
  constructor <;> nlinarith

private theorem dot_self_nonneg (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem dot_const_nonneg (x : n → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ x ⬝ᵥ ((Matrix.of fun _ _ => c) *ᵥ x) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,← mul_sum,← sum_mul]
  nlinarith [mul_nonneg hc (sq_nonneg (∑ i, x i))]

/-- An entrywise nonnegative symmetric matrix inherits a Rayleigh bound from
an upper bound on its row sums. -/
private theorem row_sum_bound (K : Matrix n n ℝ) (a : ℝ)
    (hn : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hr : ∀ i, (∑ j, K i j) ≤ a) (x : n → ℝ) :
    x ⬝ᵥ (K *ᵥ x) ≤ a * (x ⬝ᵥ x) := by
  have hleft : 2 * (x ⬝ᵥ (K *ᵥ x)) =
      ∑ i, ∑ j, K i j * (2 * x i * x j) := by
    simp only [dotProduct,Matrix.mulVec,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hright1 : (∑ i, ∑ j, K i j * (x i)^2) ≤ a * (x ⬝ᵥ x) := by
    simp only [dotProduct, ← sum_mul, mul_sum]
    apply sum_le_sum
    intro i _
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (x i))
  have hsym : (∑ i, ∑ j, K i j * (x j)^2) = ∑ i, ∑ j, K i j * (x i)^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i]
  have hbound : (∑ i, ∑ j, K i j * (2 * x i * x j)) ≤
      ∑ i, ∑ j, K i j * ((x i)^2 + (x j)^2) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x i - x j)]) (hn i j)
  simp_rw [mul_add, sum_add_distrib] at hbound
  rw [← hleft, hsym] at hbound
  linarith

/-- Transfer a Rayleigh bound for the row Gram matrix to the column Gram
matrix on a projector fixing the rows. -/
private theorem gram_bound_on_projection (Z : Matrix m n ℝ) (P : Matrix n n ℝ)
    (hs : Pᵀ = P) (hp : P * P = P) (hz : Z * P = Z)
    (hrow : ∀ y : m → ℝ, y ⬝ᵥ ((Z * Zᵀ) *ᵥ y) ≤ 35 * (y ⬝ᵥ y)) :
    ((35 : ℝ) • P - Zᵀ * Z).PosSemidef := by
  classical
  refine ⟨?_,?_⟩
  · have ht : Pᴴ = P := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hs
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, ht]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul]
  · intro x
    let u := P *ᵥ x
    let y := Z *ᵥ x
    have hPu : x ⬝ᵥ (P *ᵥ x) = u ⬝ᵥ u := by
      change x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x)
      rw [← gram_quadratic, hs, hp]
    have hZu : Z *ᵥ u = y := by
      change Z *ᵥ (P *ᵥ x) = Z *ᵥ x
      rw [mulVec_mulVec,hz]
    have hX : (Zᵀ *ᵥ y) ⬝ᵥ u = y ⬝ᵥ y := by
      rw [dotProduct_comm,dotProduct_mulVec,vecMul_transpose,hZu]
    have hCS : (y ⬝ᵥ y)^2 ≤ ((Zᵀ *ᵥ y) ⬝ᵥ (Zᵀ *ᵥ y)) * (u ⬝ᵥ u) := by
      rw [← hX]
      simpa only [dotProduct,pow_two] using sum_mul_sq_le_sq_mul_sq univ (Zᵀ *ᵥ y) u
    have hb : ((Zᵀ *ᵥ y) ⬝ᵥ (Zᵀ *ᵥ y)) ≤ 35 * (y ⬝ᵥ y) := by
      rw [← gram_quadratic, transpose_transpose]
      exact hrow y
    have hnn := dot_self_nonneg u
    have hy0 := dot_self_nonneg y
    have hn : y ⬝ᵥ y ≤ 35 * (u ⬝ᵥ u) := by
      by_cases hzero : y ⬝ᵥ y = 0
      · rw [hzero]
        exact mul_nonneg (by norm_num) hnn
      · have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne hy0 (fun he => hzero he.symm)
        have hprod := hCS.trans (mul_le_mul_of_nonneg_right hb hnn)
        have hprod' : (y ⬝ᵥ y) * (y ⬝ᵥ y) ≤ (35 * (u ⬝ᵥ u)) * (y ⬝ᵥ y) := by
          calc
            _ = (y ⬝ᵥ y)^2 := by ring
            _ ≤ 35 * (y ⬝ᵥ y) * (u ⬝ᵥ u) := hprod
            _ = _ := by ring
        exact le_of_not_gt (fun hneg => (not_lt_of_ge hprod') (mul_lt_mul_of_pos_right hneg hpos))
    rw [star_trivial,sub_mulVec,smul_mulVec_assoc,dotProduct_sub,dotProduct_smul,
      gram_quadratic,hPu]
    simpa [smul_eq_mul,u,y] using sub_nonneg.mpr hn

private theorem sum_dot {ι : Type*} [Fintype ι] (r : ι → n → ℝ) (x : n → ℝ) :
    (∑ i, r i) ⬝ᵥ x = ∑ i, (r i ⬝ᵥ x) := by
  simp only [dotProduct,Finset.sum_apply,sum_mul]
  exact sum_comm

private theorem dot_sum {ι : Type*} [Fintype ι] (x : n → ℝ) (r : ι → n → ℝ) :
    x ⬝ᵥ (∑ i, r i) = ∑ i, (x ⬝ᵥ r i) := by
  rw [dotProduct_comm,sum_dot]
  simp_rw [dotProduct_comm (r _) x]

private theorem outer_mul_vec (x y z : n → ℝ) :
    vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  ext j
  simp only [Matrix.mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  ring

private theorem mulVec_left_dot (A : Matrix n n ℝ) (x y : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm _ y, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private theorem dot_self_binary {x : n → ℝ} (h : ∀ i, x i = 0 ∨ x i = 1) :
    x ⬝ᵥ x = ∑ i, x i := by
  apply sum_congr rfl
  intro i _
  rcases h i with hi | hi <;> norm_num [hi]

/-- The diagonal of the common perpendicular projector at a column with
`t` low supports. -/
noncomputable def covarianceProjector (t : ℕ) : ℝ :=
  ((t : ℝ)^2 - 9*(t : ℝ) + 36)/63

/-- The squared norm of a binary normal column centered at the fixed
affine base point. -/
noncomputable def covarianceVariance (n t : ℕ) (a : ℝ) : ℝ :=
  (1 - 2*((15 - (t : ℝ))/21))*a + (n : ℝ)*((15 - (t : ℝ))/21)^2

structure CovarianceIncidence {α : Type*} [Fintype α]
    (L : Matrix (Fin 8) (Fin 13) ℝ) (H : Matrix α (Fin 13) ℝ) : Prop where
  lowBinary : ∀ a i, L a i = 0 ∨ L a i = 1
  highBinary : ∀ a i, H a i = 0 ∨ H a i = 1
  lowDegree : ∀ a, (∑ i, L a i) = 6
  highDegree : ∀ a, (∑ i, H a i) = 7
  lowInner : ∀ a b, a ≠ b → L a ⬝ᵥ L b = 3
  crossInner : ∀ a b, H a ⬝ᵥ L b = 3
  highInner : ∀ a b, 3 ≤ H a ⬝ᵥ H b
  rowBound : ∀ a, (∑ b, (H a ⬝ᵥ H b - 3)) ≤ 35

set_option maxHeartbeats 1500000 in
/-- The fixed-center covariance bounds apply to the normal rows after
discarding the exceptional high points. -/
theorem covariance_bounds {α : Type*} [Fintype α]
    (L : Matrix (Fin 8) (Fin 13) ℝ) (H : Matrix α (Fin 13) ℝ)
    (h : CovarianceIncidence L H) :
    ∃ t : Fin 13 → ℕ, (∀ i, t i ≤ 8) ∧ (∑ i, t i) = 48 ∧ (∑ i, t i ^ 2) = 216 ∧
      (∀ i, (∑ a, L a i) = (t i : ℝ)) ∧ (∀ a, (∑ i, (t i : ℝ)*H a i) = 24) ∧
      (∀ i, (22*(Fintype.card α : ℝ)/7 - 105) * covarianceProjector (t i) ≤
        covarianceVariance (Fintype.card α) (t i) (∑ a, H a i) ∧
        covarianceVariance (Fintype.card α) (t i) (∑ a, H a i) ≤ 35 * covarianceProjector (t i)) := by
  classical
  let one : Fin 13 → ℝ := 1
  let s : Fin 13 → ℝ := ∑ a, L a
  let v : Fin 13 → ℝ := one - (2/9 : ℝ) • s
  let P : Matrix (Fin 13) (Fin 13) ℝ :=
    1 - (1/3 : ℝ) • (Lᵀ * L) + (1/27 : ℝ) • vecMulVec s s - (3/7 : ℝ) • vecMulVec v v
  let μ : Fin 13 → ℝ := (30/42 : ℝ) • one - (2/42 : ℝ) • s
  let Z : Matrix α (Fin 13) ℝ := fun a => H a - μ
  let t (i : Fin 13) : ℕ := (univ.filter fun a : Fin 8 => L a i = 1).card
  have hLL (a b : Fin 8) : L a ⬝ᵥ L b = 3 + if a = b then 3 else 0 := by
    by_cases hab : a = b
    · subst b
      rw [dot_self_binary (h.lowBinary a),h.lowDegree]
      norm_num
    · simp [hab,h.lowInner a b hab]
  have hL1 (a : Fin 8) : L a ⬝ᵥ one = 6 := by simpa only [one,dotProduct_one] using h.lowDegree a
  have hH1 (a : α) : H a ⬝ᵥ one = 7 := by simpa only [one,dotProduct_one] using h.highDegree a
  have h11 : one ⬝ᵥ one = 13 := by norm_num [one,one_dotProduct_one]
  have hs1 : s ⬝ᵥ one = 48 := by
    simp only [s,sum_dot,hL1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have h1s : one ⬝ᵥ s = 48 := (dotProduct_comm _ _).trans hs1
  have hLs (a : Fin 8) : L a ⬝ᵥ s = 27 := by
    simp only [s,dot_sum,hLL,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true]
    norm_num
  have hsL (a : Fin 8) : s ⬝ᵥ L a = 27 := (dotProduct_comm _ _).trans (hLs a)
  have hss : s ⬝ᵥ s = 216 := by
    rw [show s = ∑ a, L a from rfl, sum_dot]
    have hsL' (a : Fin 8) : L a ⬝ᵥ (∑ b, L b) = 27 := hLs a
    simp only [hsL',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have hHs (a : α) : H a ⬝ᵥ s = 24 := by
    simp only [s,dot_sum,h.crossInner,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have hLv (a : Fin 8) : L a ⬝ᵥ v = 0 := by
    simp [v,dotProduct_sub,dotProduct_smul,smul_eq_mul,hL1,hLs]
    norm_num
  have hvL (a : Fin 8) : v ⬝ᵥ L a = 0 := (dotProduct_comm _ _).trans (hLv a)
  have hsv : s ⬝ᵥ v = 0 := by
    simp [v,dotProduct_sub,dotProduct_smul,smul_eq_mul,hs1,hss]
    norm_num
  have hvv : v ⬝ᵥ v = 7/3 := by
    simp only [v,dotProduct_sub,sub_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      h11,hs1,h1s,hss]
    norm_num
  have hμL (a : Fin 8) : μ ⬝ᵥ L a = 3 := by
    rw [dotProduct_comm]
    simp only [μ,dotProduct_sub,dotProduct_smul,smul_eq_mul,hL1,hLs]
    norm_num
  have hμ1 : μ ⬝ᵥ one = 7 := by
    simp only [μ,sub_dotProduct,smul_dotProduct,smul_eq_mul,h11,hs1]
    norm_num
  have hμ2 : μ ⬝ᵥ μ = 27/7 := by
    simp only [μ,dotProduct_sub,sub_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      h11,hs1,h1s,hss]
    norm_num
  have hHμ (a : α) : H a ⬝ᵥ μ = 27/7 := by
    simp only [μ,dotProduct_sub,dotProduct_smul,smul_eq_mul,hH1,hHs]
    norm_num
  have hsi (i : Fin 13) : s i = (t i : ℝ) := by
    have hb (a : Fin 8) : L a i = if L a i = 1 then 1 else 0 := by
      rcases h.lowBinary a i with he | he <;> simp [he]
    simp only [s,Finset.sum_apply,t,card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,Nat.cast_ite,Nat.cast_zero,sum_filter]
    exact sum_congr rfl (fun a _ => hb a)
  have ht (i : Fin 13) : t i ≤ 8 := by
    simpa [t] using card_filter_le (s := (univ : Finset (Fin 8))) (p := fun a => L a i = 1)
  have hts : (∑ i, (t i : ℝ)) = 48 := by
    simp_rw [← hsi]
    simpa only [one,dotProduct_one] using hs1
  have htss : (∑ i, (t i : ℝ)^2) = 216 := by
    simp_rw [← hsi,pow_two]
    exact hss
  have hPapply (x : Fin 13 → ℝ) :
      P *ᵥ x = x - (1/3 : ℝ) • (Lᵀ *ᵥ (L *ᵥ x)) +
        (1/27 : ℝ) • ((s ⬝ᵥ x) • s) - (3/7 : ℝ) • ((v ⬝ᵥ x) • v) := by
    simp only [P,sub_mulVec,add_mulVec,smul_mulVec_assoc,one_mulVec,mulVec_mulVec,outer_mul_vec]
  have hPL (a : Fin 8) : P *ᵥ L a = 0 := by
    have htL : Lᵀ *ᵥ (L *ᵥ L a) = (3 : ℝ) • s + (3 : ℝ) • L a := by
      ext i
      have hLi (b : Fin 8) : (L *ᵥ L a) b = 3 + if b = a then 3 else 0 := hLL b a
      simp only [Matrix.mulVec, dotProduct, transpose_apply] at hLi
      change (∑ b, L b i * (∑ j, L b j * L a j)) = _
      simp_rw [hLi,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      simp only [s,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_sum]
      apply congrArg₂ (· + ·)
      · exact sum_congr rfl (fun _ _ => mul_comm _ _)
      · ring
    rw [hPapply,htL,hsL,hvL]
    ext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    ring
  have hPv : P *ᵥ v = 0 := by
    have hLv' : L *ᵥ v = 0 := funext hLv
    rw [hPapply,hLv',mulVec_zero,hsv,hvv]
    ext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    ring
  have hPs : Pᵀ = P := by
    ext i j
    simp [P,transpose_apply,Matrix.smul_apply,Matrix.mul_apply,vecMulVec_apply,mul_comm,
      Matrix.one_apply, eq_comm]
  have hPfixed (x : Fin 13 → ℝ) (hL0 : ∀ a, L a ⬝ᵥ x = 0) (hv0 : v ⬝ᵥ x = 0) :
      P *ᵥ x = x := by
    have hr : L *ᵥ x = 0 := funext hL0
    have hs0 : s ⬝ᵥ x = 0 := by simp [s,sum_dot,hL0]
    simp [hPapply,hr,hs0,hv0,mulVec_zero]
  have hP2 : P * P = P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec]
    apply hPfixed
    · intro a
      rw [dotProduct_comm, mulVec_left_dot, hPs, hPL, dotProduct_zero]
    · rw [dotProduct_comm, mulVec_left_dot, hPs, hPv, dotProduct_zero]
  have hZfix (a : α) : P *ᵥ Z a = Z a := by
    apply hPfixed
    · intro b
      change L b ⬝ᵥ (H a - μ) = 0
      rw [dotProduct_sub, dotProduct_comm (L b) (H a), h.crossInner,
        dotProduct_comm (L b) μ, hμL, sub_self]
    · have hrow : (H a - μ) ⬝ᵥ one = 0 := by rw [sub_dotProduct,hH1,hμ1,sub_self]
      have hs0 : (H a - μ) ⬝ᵥ s = 0 := by
        simp only [s,dot_sum,sub_dotProduct,h.crossInner,hμL,sub_self,sum_const_zero]
      change v ⬝ᵥ (H a - μ) = 0
      rw [dotProduct_comm]
      simp [v,dotProduct_sub,dotProduct_smul,hrow,hs0,smul_eq_mul]
  have hZP : Z * P = Z := by
    ext a i
    have h1 := congrFun (hZfix a) i
    change (Z a ᵥ* P) i = _
    rw [← mulVec_transpose,hPs,h1]
  have hμi (i : Fin 13) : μ i = (15 - s i)/21 := by
    simp [μ,one,Pi.smul_apply,smul_eq_mul]
    ring
  have hG (a b : α) : (Z * Zᵀ) a b = (H a ⬝ᵥ H b) - 27/7 := by
    change (H a - μ) ⬝ᵥ (H b - μ) = _
    simp only [dotProduct_sub,sub_dotProduct,hHμ,dotProduct_comm μ (H b),hμ2]
    ring
  let K : Matrix α α ℝ := Z * Zᵀ + Matrix.of (fun _ _ => 6/7)
  have hKn (a b : α) : 0 ≤ K a b := by
    have hp := h.highInner a b
    simp only [K,Matrix.add_apply,Matrix.of_apply,hG]
    linarith
  have hKs (a b : α) : K a b = K b a := by
    simp only [K,Matrix.add_apply,Matrix.of_apply,hG]
    rw [dotProduct_comm (H a)]
  have hKr (a : α) : (∑ b, K a b) ≤ 35 := by
    have he (b : α) : K a b = H a ⬝ᵥ H b - 3 := by
      simp only [K,Matrix.add_apply,Matrix.of_apply,hG]
      ring
    simp only [he]
    exact h.rowBound a
  have hGram (y : α → ℝ) : y ⬝ᵥ ((Z * Zᵀ) *ᵥ y) ≤ 35 * (y ⬝ᵥ y) := by
    have hh := row_sum_bound K 35 hKn hKs hKr y
    have hJ := dot_const_nonneg y (6/7) (by norm_num)
    change y ⬝ᵥ ((Z * Zᵀ + Matrix.of (fun _ _ => 6/7)) *ᵥ y) ≤ _ at hh
    rw [add_mulVec,dotProduct_add] at hh
    linarith
  have hPd (i : Fin 13) : P i i = covarianceProjector (t i) := by
    have hLsquares : (∑ a, L a i * L a i) = s i := by
      change (∑ a, L a i * L a i) = ∑ a, L a i
      apply sum_congr rfl
      intro a _
      rcases h.lowBinary a i with he | he <;> simp [he]
    simp only [P,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,vecMulVec_apply,hLsquares,v,
      Pi.sub_apply,Pi.smul_apply,Pi.one_apply,one,covarianceProjector,hsi]
    ring
  let A := Zᵀ * Z
  have hAd (i : Fin 13) :
      A i i = covarianceVariance (Fintype.card α) (t i) (∑ a, H a i) := by
    have he (a : α) : (H a i - μ i) * (H a i - μ i) =
        (1 - 2*μ i) * H a i + (μ i)^2 := by
      rcases h.highBinary a i with hh | hh <;> rw [hh] <;> ring
    simp only [A,Matrix.mul_apply,Matrix.transpose_apply,Z,Pi.sub_apply]
    simp_rw [he]
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,hμi,hsi]
    rfl
  have hPtrace : P.trace = 4 := by
    simp only [Matrix.trace,Matrix.diag,hPd,covarianceProjector]
    rw [← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, hts, htss]
    norm_num
  have hAtrace : A.trace = 22*(Fintype.card α : ℝ)/7 := by
    change (Zᵀ * Z).trace = _
    rw [trace_gram]
    have hrow (a : α) : (∑ i, (Z a i)^2) = 22/7 := by
      have hself := dot_self_binary (h.highBinary a)
      simp only [h.highDegree] at hself
      have he : Z a ⬝ᵥ Z a = 22/7 := by
        simp only [Z,sub_dotProduct,dotProduct_sub,hself,hHμ,dotProduct_comm μ (H a),hμ2]
        norm_num
      simpa only [dotProduct, pow_two] using he
    simp only [hrow,sum_const,card_univ,nsmul_eq_mul]
    ring
  let d : ℝ := 140 - 22*(Fintype.card α : ℝ)/7
  have htrace : ((35 : ℝ) • P - A).trace = d := by
    rw [Matrix.trace_sub,Matrix.trace_smul,hPtrace,hAtrace]
    norm_num [d, smul_eq_mul]
  refine ⟨t, ht, ?_, ?_, hsi, ?_, ?_⟩
  · exact_mod_cast hts
  · exact_mod_cast htss
  · intro a
    simp_rw [← hsi, mul_comm _ (H a _)]
    exact hHs a
  · intro i
    have hAP : A * P = A := by
      change (Zᵀ * Z) * P = Zᵀ * Z
      rw [Matrix.mul_assoc,hZP]
    have hbounds :=
      projected_diagonal_bounds P A d hPs hP2 hAP
        (gram_bound_on_projection Z P hPs hP2 hZP hGram) htrace i
    rw [hPd,hAd] at hbounds
    have he : 35 - d = 22*(Fintype.card α : ℝ)/7 - 105 := by dsimp [d]; ring
    rw [he] at hbounds
    exact hbounds

end Cover56
