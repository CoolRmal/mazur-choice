import MazurZF.Defs
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Comparison with Mathlib

The definitions of `MazurZF/Defs.lean` agree with those of Mathlib.  This file is not used in the proof of the
theorem, and it does use the axiom of choice, as all of Mathlib's analysis does.
-/

namespace MazurZF.Sanity

universe u

/-- Mathlib's `ℝ` is a complete ordered field in our sense. -/
noncomputable instance : RealField ℝ where
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  zero_add := _root_.zero_add
  neg_add_cancel := _root_.neg_add_cancel
  mul_assoc := _root_.mul_assoc
  mul_comm := _root_.mul_comm
  one_mul := _root_.one_mul
  mul_add := _root_.mul_add
  zero_ne_one := _root_.zero_ne_one
  exists_inv a h := ⟨a⁻¹, mul_inv_cancel₀ h⟩
  le_refl := _root_.le_refl
  le_trans _ _ _ := _root_.le_trans
  le_antisymm _ _ := _root_.le_antisymm
  le_total := _root_.le_total
  add_le_add_left _ _ c h := by linarith
  mul_nonneg _ _ := _root_.mul_nonneg
  exists_lub S h b := ⟨sSup {x | S x}, fun x hx => le_csSup (b.imp fun _ hb _ hy => hb _ hy) hx,
    fun _ hc => csSup_le h fun _ hy => hc _ hy⟩

theorem lt_iff (a b : ℝ) : @LT.lt ℝ (instLTOfRealField ℝ) a b ↔ a < b := not_le

/-- A metric space of Mathlib is one in our sense. -/
instance ofMetricSpace (X : Type u) [_root_.MetricSpace X] : MetricSpace ℝ X where
  dist := Dist.dist
  dist_self := _root_.dist_self
  eq_of_dist_eq_zero _ _ := _root_.eq_of_dist_eq_zero
  dist_comm := _root_.dist_comm
  dist_triangle := _root_.dist_triangle

section Metric

variable {X : Type u} [_root_.MetricSpace X]

theorem isOpen_iff (U : Set X) : IsOpen ℝ (fun x => x ∈ U) ↔ _root_.IsOpen U := by
  rw [Metric.isOpen_iff]
  refine forall₂_congr fun x _ => exists_congr fun ε => and_congr (lt_iff _ _) ?_
  exact forall_congr' fun y => imp_congr ((lt_iff _ _).trans (by rw [Metric.mem_ball, _root_.dist_comm]; rfl)) Iff.rfl

theorem isClosed_iff (A : Set X) : IsClosed ℝ (fun x => x ∈ A) ↔ _root_.IsClosed A :=
  (isOpen_iff Aᶜ).trans isOpen_compl_iff

theorem isCompact_iff (A : Set X) : IsCompact ℝ (fun x => x ∈ A) ↔ _root_.IsCompact A := by
  constructor
  · intro h
    refine isCompact_of_finite_subcover fun {ι} U hU hA => ?_
    obtain ⟨L, hL, hc⟩ := h (fun V => ∃ i, V = fun x => x ∈ U i) (fun V ⟨i, e⟩ => e ▸ (isOpen_iff _).2 (hU i))
      fun x hx => (Set.mem_iUnion.1 (hA hx)).elim fun i hi => ⟨_, ⟨i, rfl⟩, hi⟩
    classical
    choose i hi using hL
    refine ⟨(L.attach.map fun V => i V.1 V.2).toFinset, fun x hx => ?_⟩
    obtain ⟨V, hV, hxV⟩ := hc x hx
    have hxi : x ∈ U (i V hV) := by rw [hi V hV] at hxV; exact hxV
    exact Set.mem_iUnion₂.2 ⟨i V hV, List.mem_toFinset.2 (List.mem_map.2 ⟨⟨V, hV⟩, List.mem_attach _ _, rfl⟩), hxi⟩
  · intro h 𝒰 ho hc
    obtain ⟨t, ht, hfin, hA⟩ := h.elim_finite_subcover_image (b := {V | 𝒰 V}) (c := fun V => {x | V x})
      (fun V hV => (isOpen_iff {x | V x}).1 (ho V hV))
      fun x hx => (hc x hx).elim fun V hV => Set.mem_iUnion₂.2 ⟨V, hV.1, hV.2⟩
    refine ⟨hfin.toFinset.toList, fun U hU => ht (by simpa using hU), fun x hx => ?_⟩
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hA hx)
    exact ⟨V, by simpa using hV, hxV⟩

theorem separable_iff : Separable ℝ X ↔ TopologicalSpace.SeparableSpace X := by
  have hd : ∀ S : Set X, (∀ (x : X) (ε : ℝ), @LT.lt ℝ (instLTOfRealField ℝ) 0 ε → ∃ y, y ∈ S ∧
      @LT.lt ℝ (instLTOfRealField ℝ) (MetricSpace.dist x y) ε) ↔ Dense S := fun S => by
    rw [Metric.dense_iff]
    refine forall₂_congr fun x ε => imp_congr (lt_iff _ _) (exists_congr fun y => ?_)
    rw [lt_iff, and_comm, Set.mem_inter_iff, Metric.mem_ball, _root_.dist_comm]; rfl
  constructor
  · rintro ⟨S, ⟨f, hf⟩, h⟩
    exact ⟨{x | S x}, Set.countable_iff_exists_injOn.2 ⟨f, fun x hx y hy e => hf x y hx hy e⟩, (hd {x | S x}).1 h⟩
  · rintro ⟨S, hS, h⟩
    obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 hS
    exact ⟨fun x => x ∈ S, ⟨f, fun x y hx hy e => hf hx hy e⟩, (hd S).2 h⟩

end Metric

/-- A real Banach space of Mathlib is one in our sense. -/
instance (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [_root_.CompleteSpace E] : BanachSpace ℝ E where
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  zero_add := _root_.zero_add
  neg_add_cancel := _root_.neg_add_cancel
  one_smul := _root_.one_smul ℝ
  mul_smul := SemigroupAction.mul_smul
  smul_add := _root_.smul_add
  add_smul := _root_.add_smul
  norm := Norm.norm
  norm_smul a x h := by rw [_root_.norm_smul, Real.norm_of_nonneg h]
  norm_neg := _root_.norm_neg
  norm_add_le := _root_.norm_add_le
  eq_zero_of_norm_eq_zero _ := norm_eq_zero.1
  complete s h := by
    have hs : CauchySeq s := Metric.cauchySeq_iff.2 fun ε hε => (h ε ((lt_iff _ _).2 hε)).imp fun N hN m hm n hn => by
      have := (lt_iff _ _).1 (hN m n hm hn)
      rwa [← sub_eq_add_neg, ← dist_eq_norm] at this
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hs
    refine ⟨x, fun ε hε => (Metric.tendsto_atTop.1 hx ε ((lt_iff _ _).1 hε)).imp fun N hN n hn => (lt_iff _ _).2 ?_⟩
    rw [← sub_eq_add_neg, ← dist_eq_norm]
    exact hN n hn

/-- The closed convex hull agrees with that of Mathlib. -/
theorem closedConvexHull_iff (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [_root_.CompleteSpace E]
    (A : Set E) (x : E) : ClosedConvexHull ℝ (fun y => y ∈ A) x ↔ x ∈ closedConvexHull ℝ A := by
  have hm : (instMetricSpaceOfBanachSpace ℝ E : MetricSpace ℝ E) = ofMetricSpace E := by
    unfold instMetricSpaceOfBanachSpace ofMetricSpace
    congr 1
    funext x y
    exact ((dist_eq_norm x y).trans (congrArg _ (sub_eq_add_neg x y))).symm
  have hc : ∀ C : Set E, @IsClosed ℝ _ E (instMetricSpaceOfBanachSpace ℝ E) (fun y => y ∈ C) ↔
      _root_.IsClosed C := fun C => by rw [hm]; exact isClosed_iff C
  have hv : ∀ C : Set E, IsConvex ℝ (fun y => y ∈ C) ↔ Convex ℝ C := fun C => by
    constructor
    · intro h x hx y hy a b ha hb hab
      have := h x y hx hy a ha (by show a ≤ 1; linarith)
      rwa [show (1 : ℝ) + -a = b by linarith] at this
    · intro h x y hx hy t h0 h1
      exact h hx hy h0 (by have : t ≤ 1 := h1; show (0 : ℝ) ≤ 1 + -t; linarith) (by show t + (1 + -t) = (1 : ℝ); ring)
  constructor
  · exact fun h => h (fun y => y ∈ closedConvexHull ℝ A) ((hc _).2 isClosed_closedConvexHull)
      ((hv _).2 convex_closedConvexHull) fun y hy => subset_closedConvexHull hy
  · exact fun h C hC hC' hA => closedConvexHull_min (t := {y | C y}) hA ((hv {y | C y}).1 hC')
      ((hc {y | C y}).1 hC) h

end MazurZF.Sanity
