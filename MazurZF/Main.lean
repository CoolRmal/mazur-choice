import MazurZF.SeparableToMazur

/-! # The equivalence -/

namespace MazurZF

universe u

/-- **Theorem.**  In classical logic with definite description, but without the axiom of choice, the
following are equivalent: Mazur's theorem on closed convex hulls of compact sets; the existence of choice
functions for sequences of nonempty compact metric spaces; the separability of all compact metric spaces.

The hypotheses `em` and `the` are the only non-constructive principles used: the proof depends on the axioms
`propext` and `Quot.sound`, and not on `Classical.choice`. -/
theorem mazur_iff_choice_iff_separable
    (em : ∀ p : Prop, p ∨ ¬ p)
    (the : ∀ α : Type u, (∃ a : α, ∀ b : α, b = a) → α)
    (R : Type) [RealField R] :
    (MazurTheorem.{u} R ↔ CompactChoice.{u} R) ∧ (CompactChoice.{u} R ↔ CompactSeparable.{u} R) := by
  have : EM := ⟨em⟩
  let i : UC.{u} := ⟨the⟩
  let _ : UC.{0} := i.down
  have h12 : MazurTheorem.{u} R → CompactChoice.{u} R := choice_of_mazur.{u}
  have h23 : CompactChoice.{u} R → CompactSeparable.{u} R := separable_of_choice.{u}
  have h31 : CompactSeparable.{u} R → MazurTheorem.{u} R := mazur_of_separable.{u}
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

end MazurZF
