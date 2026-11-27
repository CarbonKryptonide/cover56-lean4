import Cover56Upper
import Cover56Corank3
import Cover56Corank4
import Cover56Corank5

open Cover56

theorem cover_56_29_3_le_14 :
    ∃ B : Fin 14 → Finset (Fin 56),
      (∀ i, (B i).card = 29) ∧
      (∀ a b c : Fin 56, ∃ i, a ∈ B i ∧ b ∈ B i ∧ c ∈ B i) :=
  upper_bound

theorem cover_56_29_3_gt_13 :
    ¬ ∃ B : Fin 13 → Finset (Fin 56),
      (∀ i, (B i).card = 29) ∧
      (∀ a b c : Fin 56, ∃ i, a ∈ B i ∧ b ∈ B i ∧ c ∈ B i) := by
  rintro ⟨B, hsize, hcover⟩
  have h := cover_data B hsize hcover
  rcases regular_case_split B h with ⟨hu,hf1,hf2⟩ | ⟨hu,he,hp,hf⟩ | ⟨hu,hcase⟩
  · exact no_corank_three B h hu hf1 hf2
  · exact no_corank_four B h hu he hp hf
  · exact no_corank_five B h hu hcase

#print axioms cover_56_29_3_le_14
#print axioms cover_56_29_3_gt_13
