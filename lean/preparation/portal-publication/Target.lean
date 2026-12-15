import Mathlib

def wishpool_target_prop : Prop :=
  let star : SimpleGraph (Bool ⊕ (Fin 25 ⊕ Fin 25)) := {
    Adj u v :=
      match u, v with
      | .inl b, .inl d => b ≠ d
      | .inl b, .inr (.inl _) | .inr (.inl _), .inl b => b = false
      | .inl b, .inr (.inr _) | .inr (.inr _), .inl b => b = true
      | .inr _, .inr _ => False
    symm := ⟨by
      intro u v
      rcases u with (u | (u | u)) <;> rcases v with (v | (v | v))
      all_goals first | exact Ne.symm | exact id⟩
    loopless := ⟨by rintro (b | (i | i)) <;> simp⟩
  }
  ∀ χ : SimpleGraph.TopEdgeLabeling (Fin 52) (Fin 3),
    ∃ (omitted : Fin 3) (copy : (Bool ⊕ (Fin 25 ⊕ Fin 25)) ≃ Fin 52),
      star.map copy.toEmbedding ≤ (χ.labelGraph omitted)ᶜ
