import Mathlib.Tactic

namespace Cover56

open Finset
open scoped BigOperators

/-- The fixed-center covariance bounds restrict the possible column weights. -/
theorem allowed_column (n t s d a : ℕ)
    (hnlo : 38 ≤ n) (hnhi : n ≤ 40) (ht : t ≤ 8) (hs : s ≤ 1)
    (hd : d ≤ 41 - n) (ha : a + 2 * t + d = 29 + s)
    (hfixed :
      let q : ℤ := (t : ℤ)^2 - 9 * (t : ℤ) + 36
      (22 * (n : ℤ) - 735) * q ≤
        21 * (a : ℤ) * (2 * (t : ℤ) - 9) + (n : ℤ) * (15 - (t : ℤ))^2 ∧
      21 * (a : ℤ) * (2 * (t : ℤ) - 9) + (n : ℤ) * (15 - (t : ℤ))^2 ≤ 245 * q) :
    (t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 ∨ t = 7 ∨ t = 8) ∧
      (t = 0 → n = 38) := by
  rcases hfixed with ⟨hlower, hupper⟩
  have ha' : (a : ℤ) + 2 * (t : ℤ) + (d : ℤ) = 29 + (s : ℤ) := by exact_mod_cast ha
  have hd' : (d : ℤ) ≤ 41 - (n : ℤ) := by omega
  have hn1 : (38 : ℤ) ≤ n := by exact_mod_cast hnlo
  have hn2 : (n : ℤ) ≤ 40 := by exact_mod_cast hnhi
  have hs1 : (s : ℤ) ≤ 1 := by exact_mod_cast hs
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg _
  have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg _
  interval_cases t
  · refine ⟨Or.inl rfl, fun _ => ?_⟩
    norm_num at hlower hupper ha'
    omega
  · exact ⟨Or.inr (Or.inl rfl), by omega⟩
  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega⟩
  · norm_num at hlower hupper ha'; omega
  · norm_num at hlower hupper ha'; omega
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by omega⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by omega⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), by omega⟩

private theorem moment_reduce (a b d e f : ℕ)
    (h : 216 + 13 * 18 = 9 * 48 + 18 * a + 10 * b + 10 * d + 4 * e + 4 * f) :
    9 * a + 5 * (b + d) + 2 * (e + f) = 9 := by
  omega

private theorem moment_zero_case (c1 c2 c7 c8 : ℕ)
    (hm : 9 * 0 + 5 * (c1 + c8) + 2 * (c2 + c7) = 9) :
    c1 + c8 = 1 ∧ c2 + c7 = 2 := by
  omega

private theorem moment_pos_case (c0 c1 c2 c7 c8 : ℕ) (hc0 : c0 ≠ 0)
    (hm : 9 * c0 + 5 * (c1 + c8) + 2 * (c2 + c7) = 9) :
    c1 = 0 ∧ c2 = 0 ∧ c7 = 0 ∧ c8 = 0 := by
  omega

private theorem multiset_case_one (c2 c6 c7 : ℕ)
    (h1 : c2 + c7 = 2)
    (h2 : 48 + 3 * 0 + 2 * 1 + c2 = 3 * 13 + 3 * c6 + 4 * c7 + 5 * 0) :
    c2 = 0 := by
  omega

private theorem multiset_case_eight (c2 c6 c7 : ℕ)
    (h1 : c2 + c7 = 2)
    (h2 : 48 + 3 * 0 + 2 * 0 + c2 = 3 * 13 + 3 * c6 + 4 * c7 + 5 * 1) :
    c7 = 0 ∧ c2 = 2 := by
  omega

private theorem row_elim_one (m1 m6 m7 : ℕ) (hb : m1 ≤ 1)
    (h : 24 + 3 * 0 + 2 * m1 + 0 = 3 * 7 + 3 * m6 + 4 * m7 + 5 * 0) :
    m1 = 0 := by
  omega

private theorem row_elim_two_eight (m2 m6 m8 : ℕ) (hb8 : m8 ≤ 1) (hb2 : m2 ≤ 2)
    (h : 24 + 3 * 0 + 2 * 0 + m2 = 3 * 7 + 3 * m6 + 4 * 0 + 5 * m8) :
    m2 = 2 * m8 := by
  omega

private theorem mod_three_contra (m0 ms m6 : ℕ)
    (h : 25 + 3 * m0 + 2 * 0 + 0 = 3 * ms + 3 * m6 + 4 * 0 + 5 * 0) :
    False := by
  omega

private theorem split_one (a b : ℕ) (h : a + b = 1) (ha : a = 1) : b = 0 := by omega
private theorem split_zero (a b : ℕ) (h : a + b = 1) (ha : a ≠ 1) : a = 0 ∧ b = 1 := by omega
private theorem lower_sub (s j : ℕ) (h : 26 ≤ s + 2 * j) : 26 - 2 * j ≤ s := by omega
private theorem upper_sub (s j : ℕ) (h : s + 2 * j ≤ 30) : s ≤ 30 - 2 * j := by omega
private theorem contra_two_eight (s2 s8 : ℕ) (hsum : s2 = 2 * s8)
    (hlo : 44 ≤ s2) (hhi : s8 ≤ 14) : False := by omega

/-- The two column moments and the incidence constraints exclude every possible multiset. -/
theorem no_column_multisets {α : Type*} [Fintype α]
    (t : Fin 13 → ℕ) (H : α → Fin 13 → ℕ)
    (ht : ∀ i, t i = 0 ∨ t i = 1 ∨ t i = 2 ∨ t i = 3 ∨ t i = 6 ∨ t i = 7 ∨ t i = 8)
    (hzero : ∀ i, t i = 0 → Fintype.card α = 38)
    (hfirst : (∑ i, t i) = 48) (hsecond : (∑ i, t i ^ 2) = 216)
    (hbinary : ∀ a i, H a i ≤ 1) (hdegree : ∀ a, (∑ i, H a i) = 7)
    (hweighted : ∀ a, (∑ i, t i * H a i) = 24)
    (hlower : ∀ i, 26 ≤ (∑ a, H a i) + 2 * t i)
    (hupper : ∀ i, (∑ a, H a i) + 2 * t i ≤ 30)
    (hexception : Fintype.card α = 38 → ∃ f : Fin 13 → ℕ, (∑ i, t i * f i) = 25) :
    False := by
  let columns (j : ℕ) : Finset (Fin 13) := univ.filter fun i => t i = j
  let c (j : ℕ) : ℕ := (columns j).card
  let mass (w : Fin 13 → ℕ) (j : ℕ) : ℕ := ∑ i ∈ columns j, w i
  have mass_one (j : ℕ) : mass (fun _ => 1) j = c j := by simp [mass, c]
  have mass_zero (w : Fin 13 → ℕ) (j : ℕ) (hj : c j = 0) : mass w j = 0 := by
    have hempty : columns j = ∅ := card_eq_zero.mp hj
    simp [mass, hempty]
  have mass_le (a : α) (j : ℕ) : mass (H a) j ≤ c j := by
    rw [← mass_one j]
    exact sum_le_sum fun i _ => hbinary a i
  have hcount (j : ℕ) : (∑ i : Fin 13, if t i = j then 1 else 0) = c j := by
    rw [← mass_one j]
    simp only [mass, columns, sum_filter]
  have hmass_ite (w : Fin 13 → ℕ) (j : ℕ) :
      (∑ i : Fin 13, if t i = j then w i else 0) = mass w j := by
    simp only [mass, columns, sum_filter]

  -- Sum (t - 3)(t - 6) over the columns.
  have hmoment : 9 * c 0 + 5 * (c 1 + c 8) + 2 * (c 2 + c 7) = 9 := by
    have hpoint (i : Fin 13) :
        t i ^ 2 + 18 =
          9 * t i + 18 * (if t i = 0 then 1 else 0) +
            10 * (if t i = 1 then 1 else 0) + 10 * (if t i = 8 then 1 else 0) +
            4 * (if t i = 2 then 1 else 0) + 4 * (if t i = 7 then 1 else 0) := by
      rcases ht i with h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hsum :
        (∑ i : Fin 13, (t i ^ 2 + 18)) =
          ∑ i : Fin 13,
            (9 * t i + 18 * (if t i = 0 then 1 else 0) +
              10 * (if t i = 1 then 1 else 0) + 10 * (if t i = 8 then 1 else 0) +
              4 * (if t i = 2 then 1 else 0) + 4 * (if t i = 7 then 1 else 0)) :=
      sum_congr rfl fun i _ => hpoint i
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [hsecond, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      hfirst, hcount 0, hcount 1, hcount 8, hcount 2, hcount 7] at hsum
    exact moment_reduce (c 0) (c 1) (c 8) (c 2) (c 7) hsum

  -- Express the weighted sum shifted by three times the total mass.
  have shifted (w : Fin 13 → ℕ) :
      (∑ i, t i * w i) + 3 * mass w 0 + 2 * mass w 1 + mass w 2 =
        3 * (∑ i, w i) + 3 * mass w 6 + 4 * mass w 7 + 5 * mass w 8 := by
    have hpoint (i : Fin 13) :
        t i * w i + 3 * (if t i = 0 then w i else 0) +
          2 * (if t i = 1 then w i else 0) + (if t i = 2 then w i else 0) =
        3 * w i + 3 * (if t i = 6 then w i else 0) +
          4 * (if t i = 7 then w i else 0) + 5 * (if t i = 8 then w i else 0) := by
      rcases ht i with h | h | h | h | h | h | h <;> simp [h] <;> ring
    have hsum := sum_congr (rfl : (univ : Finset (Fin 13)) = univ) (fun i _ => hpoint i)
    simp only [sum_add_distrib] at hsum
    rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      hmass_ite w 0, hmass_ite w 1, hmass_ite w 2,
      hmass_ite w 6, hmass_ite w 7, hmass_ite w 8] at hsum
    exact hsum

  have total_mass (j : ℕ) :
      (∑ a, mass (H a) j) = ∑ i ∈ columns j, ∑ a, H a i := sum_comm
  have total_lower (j : ℕ) :
      c j * (26 - 2 * j) ≤ ∑ a, mass (H a) j := by
    rw [total_mass]
    calc
      c j * (26 - 2 * j) = ∑ _i ∈ columns j, (26 - 2 * j) := by simp [c]
      _ ≤ _ := sum_le_sum fun i hi => by
        have htj : t i = j := (mem_filter.mp hi).2
        have h := hlower i
        rw [htj] at h
        exact lower_sub (∑ a, H a i) j h
  have total_upper (j : ℕ) :
      (∑ a, mass (H a) j) ≤ c j * (30 - 2 * j) := by
    rw [total_mass]
    calc
      _ ≤ ∑ _i ∈ columns j, (30 - 2 * j) := sum_le_sum fun i hi => by
        have htj : t i = j := (mem_filter.mp hi).2
        have h := hupper i
        rw [htj] at h
        exact upper_sub (∑ a, H a i) j h
      _ = c j * (30 - 2 * j) := by simp [c]

  by_cases hc0 : c 0 = 0
  · rw [hc0] at hmoment
    obtain ⟨hends, hnext⟩ := moment_zero_case (c 1) (c 2) (c 7) (c 8) hmoment
    have hcounts := shifted (fun _ => 1)
    simp only [mul_one, hfirst, mass_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hc0] at hcounts
    by_cases hc1 : c 1 = 1
    · have hc8 : c 8 = 0 := split_one (c 1) (c 8) hends hc1
      rw [hc1, hc8] at hcounts
      have hc2 : c 2 = 0 := multiset_case_one (c 2) (c 6) (c 7) hnext hcounts
      have hrow (a : α) : mass (H a) 1 = 0 := by
        have h := shifted (H a)
        rw [hweighted, hdegree, mass_zero _ _ hc0, mass_zero _ _ hc2, mass_zero _ _ hc8] at h
        have hbit : mass (H a) 1 ≤ 1 := (mass_le a 1).trans_eq hc1
        exact row_elim_one (mass (H a) 1) (mass (H a) 6) (mass (H a) 7) hbit h
      have h := total_lower 1
      rw [hc1] at h
      simp_rw [hrow] at h
      rw [sum_const_zero] at h
      exact absurd h (by decide)
    · obtain ⟨hc1', hc8⟩ := split_zero (c 1) (c 8) hends hc1
      rw [hc1', hc8] at hcounts
      obtain ⟨hc7, hc2⟩ := multiset_case_eight (c 2) (c 6) (c 7) hnext hcounts
      have hrow (a : α) : mass (H a) 2 = 2 * mass (H a) 8 := by
        have h := shifted (H a)
        rw [hweighted, hdegree, mass_zero _ _ hc0, mass_zero _ _ hc1', mass_zero _ _ hc7] at h
        have hbit : mass (H a) 8 ≤ 1 := (mass_le a 8).trans_eq hc8
        have hpair : mass (H a) 2 ≤ 2 := (mass_le a 2).trans_eq hc2
        exact row_elim_two_eight (mass (H a) 2) (mass (H a) 6) (mass (H a) 8) hbit hpair h
      have hsum : (∑ a, mass (H a) 2) = 2 * (∑ a, mass (H a) 8) := by
        simp_rw [hrow]
        rw [← mul_sum]
      have hlo := total_lower 2
      have hhi := total_upper 8
      rw [hc2] at hlo
      rw [hc8] at hhi
      exact contra_two_eight (∑ a, mass (H a) 2) (∑ a, mass (H a) 8) hsum hlo hhi
  · obtain ⟨hc1, hc2, hc7, hc8⟩ := moment_pos_case (c 0) (c 1) (c 2) (c 7) (c 8) hc0 hmoment
    have hnonempty : (columns 0).Nonempty := card_pos.mp (Nat.pos_of_ne_zero hc0)
    obtain ⟨i, hi⟩ := hnonempty
    have ht0 : t i = 0 := (mem_filter.mp hi).2
    obtain ⟨f, hf⟩ := hexception (hzero i ht0)
    have h := shifted f
    rw [hf, mass_zero _ _ hc1, mass_zero _ _ hc2, mass_zero _ _ hc7, mass_zero _ _ hc8] at h
    exact mod_three_contra (mass f 0) (∑ i, f i) (mass f 6) h

end Cover56
