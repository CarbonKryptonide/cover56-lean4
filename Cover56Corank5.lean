import Cover56Corank5Data
import Cover56Covariance
import Cover56Arithmetic

namespace Cover56

open Finset Matrix
open CoveringDesigns CoveringDesigns.AffineCapacity CoveringDesigns.BoundaryIncidence

private theorem all_high_seven (B : Blocks) (h : CoverData B) (he : eta B 6 = 0)
    {y : Pt} (hy : y ∈ highPoints B 6) : indexedDegree B y = 7 := by
  have hl := high_degree B 6 h.degree hy
  have hu : indexedDegree B y - 7 ≤ eta B 6 := by
    unfold eta
    exact single_le_sum (f := fun z => indexedDegree B z - (6 + 1)) (fun _ _ => Nat.zero_le _) hy
  omega

private theorem exceptional_weighted_sum (B : Blocks) (h : CoverData B)
    (het0 : eta B 6 = 0) (hp1 : positiveCount B 6 3 = 1)
    (hF38 : (regular B).card = 38)
    (hS : (lowSupports B).card = 8)
    (hdef : ∀ x : LowSix B, deficit B 6 3 x = 0 ∨ deficit B 6 3 x = 3)
    (t : Fin 13 → ℕ)
    (htS : ∀ i : Fin 13, (∑ r ∈ lowSupports B, r i) = (t i : ℝ)) :
    ∃ f : Fin 13 → ℕ, (∑ i, t i * f i) = 25 := by
  classical
  let F := regular B
  let E := highPoints B 6 \ F
  let S := lowSupports B
  let Pos := positiveLows B
  have hE3 : E.card = 3 := by
    have hc := card_sdiff_add_card_eq_card (regular_mem_high B)
    have hh := high_card_add_excess B h
    change E.card + F.card = (highPoints B 6).card at hc
    change F.card = 38 at hF38
    omega
  have hPos : Pos.card = 1 := hp1
  obtain ⟨x0, hx0⟩ := card_eq_one.mp hPos
  have hPos0 : 0 < deficit B 6 3 x0 :=
    (mem_filter.mp (show x0 ∈ Pos by rw [hx0]; simp)).2
  have hδ0 : deficit B 6 3 x0 = 3 := by
    rcases hdef x0 with hz | hz <;> omega
  have hrest (x : LowSix B) (hx : x ≠ x0) : deficit B 6 3 x = 0 := by
    by_contra hne
    have hm : x ∈ Pos := mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hne⟩
    rw [hx0, mem_singleton] at hm
    exact hx hm
  have hreg0 (y : Pt) (hy : y ∈ F) : excess B 3 x0.val y = 0 := by
    have hneq := low_ne_high B 6 x0 (regular_mem_high B hy)
    simp [excess, hneq, (mem_filter.mp hy).2.2 x0]
  have hEpos (y : Pt) (hy : y ∈ E) : 1 ≤ excess B 3 x0.val y := by
    have hh := mem_sdiff.mp hy
    by_contra hno
    have hz : excess B 3 x0.val y = 0 := by omega
    apply hh.2
    refine mem_filter.mpr ⟨hh.1, all_high_seven B h het0 hh.1, ?_⟩
    intro x
    by_cases he : x = x0
    · subst x
      have hne := low_ne_high B 6 x0 hh.1
      have hf := h.pair _ _ hne
      simp [excess, hne] at hz
      omega
    · exact zero_deficit_pair B h x (hrest x he) hh.1
  have hEsum : (∑ y ∈ E, excess B 3 x0.val y) = 3 := by
    have hsd := sum_sdiff (f := fun y => excess B 3 x0.val y) (regular_mem_high B)
    change (∑ y ∈ E, excess B 3 x0.val y) + (∑ y ∈ F, excess B 3 x0.val y) =
      deficit B 6 3 x0 at hsd
    have hzero : (∑ y ∈ F, excess B 3 x0.val y) = 0 :=
      sum_eq_zero (fun y hy => hreg0 y hy)
    rwa [hzero, add_zero, hδ0] at hsd
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < E.card by omega)
  have hey : excess B 3 x0.val y = 1 := by
    have hmin := hEpos y hy
    by_contra hno
    have hlt : 1 < excess B 3 x0.val y := by omega
    have hf := sum_lt_sum (s := E) (f := fun _ => (1 : ℕ))
      (g := fun z => excess B 3 x0.val z) (fun z hz => hEpos z hz)
      ⟨y, hy, hlt⟩
    rw [sum_const, smul_eq_mul, mul_one, hE3, hEsum] at hf
    exact Nat.lt_irrefl 3 hf
  have hyh := (mem_sdiff.mp hy).1
  have hpair0 : indexedSubsetDegree B {x0.val, y} = 4 := by
    have hxy := low_ne_high B 6 x0 hyh
    have hf := h.pair _ _ hxy
    simp [excess, hxy] at hey
    omega
  have h0mem : lowRow B x0 ∈ S := mem_image_of_mem _ (mem_univ x0)
  have hdot (r : Fin 13 → ℝ) (hr : r ∈ S) :
      (∑ i, r i * row B y i) = 3 + if r = lowRow B x0 then 1 else 0 := by
    by_cases he : r = lowRow B x0
    · rw [he, if_pos rfl, lowRow, row_dot, hpair0]
      norm_num
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hr
      have hne : x ≠ x0 := fun hy => he (congrArg (lowRow B) hy)
      rw [if_neg he, lowRow, row_dot, zero_deficit_pair B h x (hrest x hne) hyh]
      norm_num
  have hreal : (∑ i : Fin 13, (t i : ℝ) * row B y i) = 25 := by
    calc
      (∑ i : Fin 13, (t i : ℝ) * row B y i)
          = ∑ i : Fin 13, (∑ r ∈ S, r i) * row B y i := by
            refine sum_congr rfl fun i _ => ?_
            rw [htS i]
      _ = ∑ i : Fin 13, ∑ r ∈ S, r i * row B y i := by
            refine sum_congr rfl fun i _ => sum_mul ..
      _ = ∑ r ∈ S, ∑ i : Fin 13, r i * row B y i := sum_comm
      _ = ∑ r ∈ S, (3 + if r = lowRow B x0 then (1 : ℝ) else 0) :=
            sum_congr rfl hdot
      _ = (∑ _r ∈ S, (3 : ℝ)) + ∑ r ∈ S, (if r = lowRow B x0 then (1 : ℝ) else 0) :=
            sum_add_distrib
      _ = 25 := by
            rw [sum_const, nsmul_eq_mul, hS, sum_ite_eq', if_pos h0mem]
            norm_num
  let Y (i : Fin 13) : ℕ := if y ∈ B i then 1 else 0
  refine ⟨Y, ?_⟩
  have hcast (i : Fin 13) : (Y i : ℝ) = row B y i := by simp [Y, AffineCapacity.row]
  have hEq : ((∑ i : Fin 13, t i * Y i : ℕ) : ℝ) = ((25 : ℕ) : ℝ) := by
    push_cast
    simpa only [hcast] using hreal
  exact Nat.cast_injective hEq

private theorem col_s_bound (s p e : ℕ) (h1 : s ≤ p) (h2 : e + p = 1) : s ≤ 1 := by omega
private theorem col_d_bound (d E n e : ℕ) (h1 : d ≤ E) (h2 : E + n + e = 41) : d ≤ 41 - n := by omega
private theorem col_ad_range (n t s d a : ℕ) (hnl : 38 ≤ n) (hs : s ≤ 1)
    (hd : d ≤ 41 - n) (hsum : a + 2 * t + d = 29 + s) :
    a + 2 * t ≥ 26 ∧ a + 2 * t ≤ 30 := by omega

private theorem covariance_to_allowed (n t s d a : ℕ)
    (hnlo : 38 ≤ n) (hnhi : n ≤ 40) (ht : t ≤ 8) (hs : s ≤ 1)
    (hd : d ≤ 41 - n) (ha : a + 2 * t + d = 29 + s)
    (hb : (22 * (n : ℝ) / 7 - 105) * covarianceProjector t ≤ covarianceVariance n t a ∧
          covarianceVariance n t a ≤ 35 * covarianceProjector t) :
    (t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 ∨ t = 7 ∨ t = 8) ∧ (t = 0 → n = 38) := by
  unfold covarianceProjector covarianceVariance at hb
  have h1 : (22 * (n : ℝ) - 735) * ((t : ℝ)^2 - 9 * t + 36) ≤
      21 * (a : ℝ) * (2 * t - 9) + n * (15 - t)^2 := by
    have hmul : 441 * ((22 * (n : ℝ) / 7 - 105) * (((t : ℝ)^2 - 9 * t + 36) / 63)) ≤
        441 * ((1 - 2 * ((15 - (t : ℝ)) / 21)) * a + n * ((15 - (t : ℝ)) / 21)^2) :=
      mul_le_mul_of_nonneg_left hb.1 (by norm_num)
    linarith
  have h2 : 21 * (a : ℝ) * (2 * t - 9) + n * (15 - t)^2 ≤
      245 * ((t : ℝ)^2 - 9 * t + 36) := by
    have hmul : 441 * ((1 - 2 * ((15 - (t : ℝ)) / 21)) * a + n * ((15 - (t : ℝ)) / 21)^2) ≤
        441 * (35 * (((t : ℝ)^2 - 9 * t + 36) / 63)) :=
      mul_le_mul_of_nonneg_left hb.2 (by norm_num)
    linarith
  have h1' : (22 * (n : ℤ) - 735) * ((t : ℤ)^2 - 9 * t + 36) ≤
      21 * (a : ℤ) * (2 * t - 9) + n * (15 - t)^2 := by exact_mod_cast h1
  have h2' : 21 * (a : ℤ) * (2 * t - 9) + n * (15 - t)^2 ≤
      245 * ((t : ℤ)^2 - 9 * t + 36) := by exact_mod_cast h2
  exact allowed_column n t s d a hnlo hnhi ht hs hd ha ⟨h1', h2'⟩

theorem no_exceptional_corank_five (B : Blocks) (h : CoverData B)
    (hu : corank B = 5)
    (hex : (eta B 6 = 0 ∧ positiveCount B 6 3 = 1) ∨
      (eta B 6 = 1 ∧ positiveCount B 6 3 = 0))
    (hnl : 38 ≤ (regular B).card) (hnu : (regular B).card ≤ 40)
    (h38 : (regular B).card = 38 → eta B 6 = 0 ∧ positiveCount B 6 3 = 1) :
    False := by
  classical
  let F := regular B
  let E := highPoints B 6 \ F
  let S := lowSupports B
  let Pos := positiveLows B
  let n := Fintype.card ↥F
  have hn : n = F.card := Fintype.card_coe _
  have hsum : eta B 6 + positiveCount B 6 3 = 1 := by
    rcases hex with ⟨he, hp⟩ | ⟨he, hp⟩ <;> omega
  have hr := tight_rank_eq B h hu (by omega : 15 + eta B 6 + positiveCount B 6 3 = 2 * (13 - 5))
  have hstruct := tight_low_structure B h hr (Or.inl (by omega))
  have hweight := low_weighted_sum B h hstruct.2.1 hstruct.2.2
  have hp : Pos.card = positiveCount B 6 3 := rfl
  have hS : S.card = 8 := by
    have hs := hweight (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_coe] at hs
    change ((lowPoints B 6).card : ℝ) + (Pos.card : ℝ) = 2 * (S.card : ℝ) at hs
    rw [low_card B h, hp] at hs
    have hn' : 15 + eta B 6 + positiveCount B 6 3 = 2 * S.card := by exact_mod_cast hs
    omega
  have hE : E.card + n + eta B 6 = 41 := by
    have hc := card_sdiff_add_card_eq_card (regular_mem_high B)
    change E.card + F.card = (highPoints B 6).card at hc
    rw [hn, hc]
    exact high_card_add_excess B h
  let eL : Fin 8 ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let L : Matrix (Fin 8) (Fin 13) ℝ := fun i => (eL i).val
  let H : Matrix ↥F (Fin 13) ℝ := fun i => row B i.val
  have hrep (a : Fin 8) : ∃ x : LowSix B, lowRow B x = L a := by
    obtain ⟨x, _, hx⟩ := mem_image.mp (eL a).property
    exact ⟨x, hx⟩
  choose l hl using hrep
  have hL (i : Fin 13) : (∑ a, L a i) = ∑ r ∈ S, r i := by
    have hh := Fintype.sum_equiv eL (fun a => L a i) (fun r : ↥S => r.val i) (fun _ => rfl)
    simpa only [sum_coe_sort S (fun r => r i)] using hh
  have hdata : CovarianceIncidence L H := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, normal_row_bound B h⟩
    · intro a i
      rw [← hl a]
      exact row_binary B (l a).val i
    · intro a i
      exact row_binary B a.val i
    · intro a
      rw [← hl a, lowRow, row_sum, low_degree]
      norm_num
    · intro a
      change (∑ i, row B a.val i) = 7
      rw [row_sum, regular_degree B 6 3 a.property]
      norm_num
    · intro a b hneq
      rw [← hl a, ← hl b]
      have hneq' : lowRow B (l a) ≠ lowRow B (l b) := by
        rw [hl a, hl b]
        exact fun he => hneq (eL.injective (Subtype.ext he))
      change (∑ i, row B (l a).val i * row B (l b).val i) = 3
      rw [row_dot, hstruct.1 _ _ hneq']
      norm_num
    · intro a b
      rw [← hl b]
      change (∑ i, row B a.val i * row B (l b).val i) = 3
      rw [row_dot, BoundaryIncidence.pair_comm, (mem_filter.mp a.property).2.2 (l b)]
      norm_num
    · intro a b
      change 3 ≤ ∑ i, row B a.val i * row B b.val i
      rw [row_dot]
      by_cases hab : a = b
      · subst b
        rw [BoundaryIncidence.pair_self, regular_degree B 6 3 a.property]
        norm_num
      · exact_mod_cast h.pair _ _ (fun he => hab (Subtype.ext he))
  obtain ⟨t, ht, htsum, htsq, htL, htH, hBounds⟩ := covariance_bounds L H hdata
  let HN (a : ↥F) (i : Fin 13) : ℕ := if a.val ∈ B i then 1 else 0
  let a (i : Fin 13) := ∑ x, HN x i
  let s (i : Fin 13) := (Pos.filter (fun x => x.val ∈ B i)).card
  let d (i : Fin 13) := (E.filter (fun x => x ∈ B i)).card
  have hH_cast (x : ↥F) (i : Fin 13) : (HN x i : ℝ) = H x i := by
    simp [HN, H, AffineCapacity.row]
  have hAd (i : Fin 13) : (a i : ℝ) = ∑ b, H b i := by
    simp only [a, Nat.cast_sum, hH_cast]
  have hsum_cols (i : Fin 13) : a i + 2 * t i + d i = 29 + s i := by
    have hScol : (s i : ℝ) = ∑ x ∈ Pos, lowRow B x i := by
      simp [s, lowRow, AffineCapacity.row, ← sum_filter]
    have hLow := hweight (fun r => r i)
    rw [← hL, htL, ← hScol, sum_coe_sort (lowPoints B 6) (fun x => row B x i)] at hLow
    have hhigh := sum_sdiff (f := fun x => row B x i) (regular_mem_high B)
    change (∑ x ∈ E, row B x i) + (∑ x ∈ F, row B x i) = _ at hhigh
    rw [row_on_column B E i, ← sum_coe_sort F (fun x => row B x i)] at hhigh
    change (d i : ℝ) + (∑ x, H x i) = _ at hhigh
    rw [← hAd] at hhigh
    have hall := sum_sdiff (f := fun x => row B x i) (subset_univ (lowPoints B 6))
    change (∑ x ∈ highPoints B 6, row B x i) + (∑ x ∈ lowPoints B 6, row B x i) = _ at hall
    rw [total_column B h i] at hall
    have he : (a i : ℝ) + 2 * t i + d i = 29 + s i := by linarith
    exact_mod_cast he
  have hnl' : 38 ≤ n := hn.symm ▸ hnl
  have hnu' : n ≤ 40 := hn.symm ▸ hnu
  have hs (i : Fin 13) : s i ≤ 1 := by
    have hc : s i ≤ Pos.card := card_filter_le (s := Pos) (p := fun x => x.val ∈ B i)
    rw [hp] at hc
    exact col_s_bound (s i) (positiveCount B 6 3) (eta B 6) hc hsum
  have hd (i : Fin 13) : d i ≤ 41 - n := by
    have hc : d i ≤ E.card := card_filter_le (s := E) (p := fun x => x ∈ B i)
    exact col_d_bound (d i) E.card n (eta B 6) hc hE
  have had (i : Fin 13) : a i + 2 * t i ≥ 26 ∧ a i + 2 * t i ≤ 30 :=
    col_ad_range n (t i) (s i) (d i) (a i) hnl' (hs i) (hd i) (hsum_cols i)
  have hallT (i : Fin 13) :
      (t i = 0 ∨ t i = 1 ∨ t i = 2 ∨ t i = 3 ∨ t i = 6 ∨ t i = 7 ∨ t i = 8) ∧
      (t i = 0 → n = 38) := by
    have hb := hBounds i
    rw [← hAd] at hb
    exact covariance_to_allowed n (t i) (s i) (d i) (a i)
      hnl' hnu' (ht i) (hs i) (hd i) (hsum_cols i) hb
  have hEweighted : n = 38 → ∃ f : Fin 13 → ℕ, (∑ i, t i * f i) = 25 := by
    intro h38'
    have hF38 : (regular B).card = 38 := hn.symm.trans h38'
    obtain ⟨het0, hp1⟩ := h38 hF38
    exact exceptional_weighted_sum B h het0 hp1 hF38 hS hstruct.2.2 t
      (fun i => (hL i).symm.trans (htL i))
  have hrowDegree (x : ↥F) : (∑ i, HN x i) = 7 := by
    have hEq : ((∑ i : Fin 13, HN x i : ℕ) : ℝ) = ((7 : ℕ) : ℝ) := by
      push_cast
      simpa only [hH_cast] using hdata.highDegree x
    exact Nat.cast_injective hEq
  have hrowT (x : ↥F) : (∑ i, t i * HN x i) = 24 := by
    have hEq : ((∑ i : Fin 13, t i * HN x i : ℕ) : ℝ) = ((24 : ℕ) : ℝ) := by
      push_cast
      simpa only [hH_cast] using htH x
    exact Nat.cast_injective hEq
  exact no_column_multisets t HN (fun i => (hallT i).1) (fun i => (hallT i).2)
    htsum htsq (fun x i => by dsimp only [HN]; split_ifs <;> decide)
    hrowDegree hrowT (fun i => (had i).1) (fun i => (had i).2) hEweighted

theorem no_corank_five (B : Blocks) (h : CoverData B) (hu : corank B = 5)
    (hcase :
      (eta B 6 = 0 ∧ positiveCount B 6 3 = 0 ∧ (regular B).card = 41) ∨
      (eta B 6 = 0 ∧ positiveCount B 6 3 = 1 ∧ 38 ≤ (regular B).card ∧ (regular B).card ≤ 40) ∨
      (eta B 6 = 1 ∧ positiveCount B 6 3 = 0 ∧ (regular B).card = 39)) : False := by
  rcases hcase with ⟨he, hp, _⟩ | ⟨he, hp, hlo, hhi⟩ | ⟨he, hp, hf⟩
  · exact no_zero_deficit_odd B h he hp
  · exact no_exceptional_corank_five B h hu (Or.inl ⟨he, hp⟩) hlo hhi (fun _ => ⟨he, hp⟩)
  · exact no_exceptional_corank_five B h hu (Or.inr ⟨he, hp⟩)
      (by rw [hf]; decide) (by rw [hf]; decide)
      (fun h38 => absurd (hf.symm.trans h38) (by decide))

end Cover56
