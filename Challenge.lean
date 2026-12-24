/-!
# Mazur's theorem and choice for compact metric spaces: the statement

This file imports nothing except Lean's own prelude.  It repeats the definitions of `MazurZF/Defs.lean` and
states the theorem.  The real numbers enter as an arbitrary complete ordered field `R`, sets are predicates,
and compactness is the open cover property.

`comparator.json` permits only the axioms `propext` and `Quot.sound`.  This matters: with
`Classical.choice` each of the three statements is provable, and the equivalence would say nothing.
-/

namespace MazurZF

universe u

/-- A Dedekind complete ordered field.  Up to isomorphism, `ℝ` is the only one. -/
class RealField (R : Type) extends Add R, Zero R, Neg R, Mul R, One R, LE R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  neg_add_cancel : ∀ a : R, -a + a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : R) ≠ 1
  exists_inv : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ a b c : R, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : R, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ a b c : R, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : R, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  /-- A nonempty set that is bounded above has a least upper bound. -/
  exists_lub : ∀ S : R → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) →
    ∃ s, (∀ x, S x → x ≤ s) ∧ ∀ b, (∀ x, S x → x ≤ b) → s ≤ b

/-- In a linear order, `a < b` means that `b ≤ a` fails. -/
instance (R : Type) [RealField R] : LT R := ⟨fun a b => ¬ b ≤ a⟩

/-- A metric on `X` with values in `R`. -/
class MetricSpace (R : Type) [RealField R] (X : Type u) where
  dist : X → X → R
  dist_self : ∀ x, dist x x = 0
  eq_of_dist_eq_zero : ∀ x y, dist x y = 0 → x = y
  dist_comm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- The metric of a subset. -/
instance (R : Type) [RealField R] (X : Type u) [MetricSpace R X] (A : X → Prop) :
    MetricSpace R {x // A x} where
  dist x y := MetricSpace.dist x.1 y.1
  dist_self x := MetricSpace.dist_self x.1
  eq_of_dist_eq_zero x y h := Subtype.ext (MetricSpace.eq_of_dist_eq_zero x.1 y.1 h)
  dist_comm x y := MetricSpace.dist_comm x.1 y.1
  dist_triangle x y z := MetricSpace.dist_triangle x.1 y.1 z.1

section Topology

variable (R : Type) [RealField R] {X : Type u} [MetricSpace R X]

def IsOpen (U : X → Prop) : Prop :=
  ∀ x, U x → ∃ ε : R, 0 < ε ∧ ∀ y, MetricSpace.dist x y < ε → U y

def IsClosed (A : X → Prop) : Prop := IsOpen R fun x => ¬ A x

/-- Every cover of `A` by open sets has a finite subcover.  A family of sets is a predicate `𝒰` on
sets, and a finite subfamily is given by a list. -/
def IsCompact (A : X → Prop) : Prop :=
  ∀ 𝒰 : (X → Prop) → Prop, (∀ U, 𝒰 U → IsOpen R U) → (∀ x, A x → ∃ U, 𝒰 U ∧ U x) →
    ∃ L : List (X → Prop), (∀ U, U ∈ L → 𝒰 U) ∧ ∀ x, A x → ∃ U, U ∈ L ∧ U x

variable (X) in
def CompactSpace : Prop := IsCompact R fun _ : X => True

variable (X) in
/-- There is a countable dense set `S`; countable means that some map to `ℕ` is injective on `S`. -/
def Separable : Prop :=
  ∃ S : X → Prop, (∃ f : X → Nat, ∀ x y, S x → S y → f x = f y → x = y) ∧
    ∀ (x : X) (ε : R), 0 < ε → ∃ y, S y ∧ MetricSpace.dist x y < ε

end Topology

/-- A real Banach space.  Homogeneity `‖a • x‖ = |a| ‖x‖` is stated as the two conditions
`norm_smul` (for `0 ≤ a`) and `norm_neg`. -/
class BanachSpace (R : Type) [RealField R] (E : Type u) extends Add E, Zero E, Neg E, SMul R E where
  add_assoc : ∀ x y z : E, x + y + z = x + (y + z)
  add_comm : ∀ x y : E, x + y = y + x
  zero_add : ∀ x : E, 0 + x = x
  neg_add_cancel : ∀ x : E, -x + x = 0
  one_smul : ∀ x : E, (1 : R) • x = x
  mul_smul : ∀ (a b : R) (x : E), (a * b) • x = a • b • x
  smul_add : ∀ (a : R) (x y : E), a • (x + y) = a • x + a • y
  add_smul : ∀ (a b : R) (x : E), (a + b) • x = a • x + b • x
  norm : E → R
  norm_smul : ∀ (a : R) (x : E), 0 ≤ a → norm (a • x) = a * norm x
  norm_neg : ∀ x : E, norm (-x) = norm x
  norm_add_le : ∀ x y : E, norm (x + y) ≤ norm x + norm y
  eq_zero_of_norm_eq_zero : ∀ x : E, norm x = 0 → x = 0
  /-- Every Cauchy sequence converges. -/
  complete : ∀ s : Nat → E,
    (∀ ε : R, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → norm (s m + -s n) < ε) →
    ∃ x, ∀ ε : R, 0 < ε → ∃ N, ∀ n, N ≤ n → norm (s n + -x) < ε

theorem BanachSpace.norm_zero (R : Type) [RealField R] (E : Type u) [BanachSpace R E] :
    norm (0 : E) = (0 : R) := by
  have zm : ∀ a : R, 0 * a = 0 := fun a => by
    have h : 0 * a + 0 * a = 0 * a := by
      rw [RealField.mul_comm, ← RealField.mul_add, RealField.zero_add]
    have h2 := congrArg (fun t => -(0 * a) + t) h
    simp only [← RealField.add_assoc, RealField.neg_add_cancel, RealField.zero_add] at h2
    exact h2
  have sz : (0 : R) • (0 : E) = 0 := by
    have h : (0 : R) • (0 : E) + (0 : R) • (0 : E) = (0 : R) • (0 : E) := by
      rw [← BanachSpace.smul_add, BanachSpace.zero_add]
    have h2 := congrArg (fun t => -((0 : R) • (0 : E)) + t) h
    simp only [← BanachSpace.add_assoc (R := R), BanachSpace.neg_add_cancel (R := R),
      BanachSpace.zero_add (R := R)] at h2
    exact h2
  have h := BanachSpace.norm_smul (0 : R) (0 : E) (RealField.le_refl 0)
  rw [sz, zm] at h
  exact h

theorem BanachSpace.neg_add_rev (R : Type) [RealField R] {E : Type u} [BanachSpace R E] (x y : E) :
    y + -x = -(x + -y) := by
  have key : ∀ a b : E, a + b = 0 → b = -a := fun a b h => by
    have h2 := congrArg (fun t => -a + t) h
    simp only [← BanachSpace.add_assoc (R := R), BanachSpace.neg_add_cancel (R := R),
      BanachSpace.zero_add (R := R)] at h2
    rw [h2, BanachSpace.add_comm (R := R), BanachSpace.zero_add (R := R)]
  apply key
  rw [BanachSpace.add_assoc (R := R), ← BanachSpace.add_assoc (R := R) (-y),
    BanachSpace.neg_add_cancel (R := R), BanachSpace.zero_add (R := R),
    BanachSpace.add_comm (R := R), BanachSpace.neg_add_cancel (R := R)]

/-- The metric `‖x - y‖` of a Banach space. -/
instance (R : Type) [RealField R] (E : Type u) [BanachSpace R E] : MetricSpace R E where
  dist x y := BanachSpace.norm (x + -y)
  dist_self x := by
    rw [BanachSpace.add_comm (R := R), BanachSpace.neg_add_cancel (R := R), BanachSpace.norm_zero]
  eq_of_dist_eq_zero x y h := by
    have h1 := congrArg (fun t => t + y) (BanachSpace.eq_zero_of_norm_eq_zero _ h)
    simp only [BanachSpace.add_assoc (R := R), BanachSpace.neg_add_cancel (R := R),
      BanachSpace.zero_add (R := R)] at h1
    rw [BanachSpace.add_comm (R := R), BanachSpace.zero_add (R := R)] at h1
    exact h1
  dist_comm x y := by rw [BanachSpace.neg_add_rev R y x, BanachSpace.norm_neg]
  dist_triangle x y z := by
    have h := BanachSpace.norm_add_le (R := R) (x + -y) (y + -z)
    rw [BanachSpace.add_assoc (R := R), ← BanachSpace.add_assoc (R := R) (-y),
      BanachSpace.neg_add_cancel (R := R), BanachSpace.zero_add (R := R)] at h
    exact h

section Convexity

variable (R : Type) [RealField R] {E : Type u} [BanachSpace R E]

def IsConvex (A : E → Prop) : Prop :=
  ∀ x y, A x → A y → ∀ t : R, 0 ≤ t → t ≤ 1 → A (t • x + (1 + -t) • y)

/-- The closed convex hull: the intersection of all closed convex sets containing `A`. -/
def ClosedConvexHull (A : E → Prop) : E → Prop := fun x =>
  ∀ C : E → Prop, IsClosed R C → IsConvex R C → (∀ y, A y → C y) → C x

end Convexity

/-- **Mazur's theorem**: in every Banach space the closed convex hull of a compact set is compact. -/
def MazurTheorem (R : Type) [RealField R] : Prop :=
  ∀ (E : Type u) [BanachSpace R E] (A : E → Prop), IsCompact R A → IsCompact R (ClosedConvexHull R A)

/-- Every sequence of nonempty compact metric spaces has a choice function. -/
def CompactChoice (R : Type) [RealField R] : Prop :=
  ∀ (K : Nat → Type u) [∀ n, MetricSpace R (K n)], (∀ n, CompactSpace R (K n)) →
    (∀ n, Nonempty (K n)) → Nonempty (∀ n, K n)

/-- Every compact metric space is separable. -/
def CompactSeparable (R : Type) [RealField R] : Prop :=
  ∀ (K : Type u) [MetricSpace R K], CompactSpace R K → Separable R K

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
  sorry

end MazurZF
