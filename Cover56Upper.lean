import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Choose

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Cover56

/-- The fourteen affine planes of the binary cube. -/
private def plane : Fin 14 → Finset (Fin 8) :=
  ![{0, 2, 4, 6}, {1, 3, 5, 7}, {0, 1, 4, 5}, {2, 3, 6, 7},
    {0, 3, 4, 7}, {1, 2, 5, 6}, {0, 1, 2, 3}, {4, 5, 6, 7},
    {0, 2, 5, 7}, {1, 3, 4, 6}, {0, 1, 6, 7}, {2, 3, 4, 5},
    {0, 3, 5, 6}, {1, 2, 4, 7}]

private theorem plane_covers : ∀ a b c : Fin 8,
    ∃ i, a ∈ plane i ∧ b ∈ plane i ∧ c ∈ plane i := by
  decide

private def part (x : Fin 56) : Fin 8 :=
  ⟨x.val / 7, by omega⟩

private def expanded (i : Fin 14) : Finset (Fin 56) :=
  Finset.univ.filter (fun x => part x ∈ plane i)

private theorem expanded_small : ∀ i, (expanded i).card ≤ 29 := by
  decide

end Cover56

open Cover56 in
theorem Cover56.upper_bound : ∃ B : Fin 14 → Finset (Fin 56),
    (∀ i, (B i).card = 29) ∧ (∀ a b c : Fin 56, ∃ i, a ∈ B i ∧ b ∈ B i ∧ c ∈ B i) := by
  have hpad (i : Fin 14) : ∃ B : Finset (Fin 56),
      expanded i ⊆ B ∧ B.card = 29 := by
    obtain ⟨B, hB, -, hcard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (expanded i)) (expanded_small i)
      (show 29 ≤ (Finset.univ : Finset (Fin 56)).card by simp)
    exact ⟨B, hB, hcard⟩
  choose B hB hsize using hpad
  refine ⟨B, hsize, ?_⟩
  intro a b c
  obtain ⟨i, ha, hb, hc⟩ := plane_covers (part a) (part b) (part c)
  exact ⟨i, hB i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩),
    hB i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩),
    hB i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩
