import MazurZF.Order

/-! # Compactness in metric spaces, without choice -/

namespace MazurZF

universe u v

open MetricSpace

section Lists

theorem list_choice {α : Type u} {β : Type v} (P : α → β → Prop) (L : List α)
    (h : ∀ a, a ∈ L → ∃ b, P a b) :
    ∃ M : List β, (∀ b, b ∈ M → ∃ a, a ∈ L ∧ P a b) ∧ ∀ a, a ∈ L → ∃ b, b ∈ M ∧ P a b := by
  induction L with
  | nil => exact ⟨[], fun b hb => (List.not_mem_nil hb).elim, fun b hb => (List.not_mem_nil hb).elim⟩
  | cons a L ih =>
    obtain ⟨M, h1, h2⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    refine ⟨b :: M, fun c hc => ?_, fun c hc => ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨a, List.mem_cons_self, hb⟩
      · obtain ⟨a', ha', h'⟩ := h1 c hc
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨b, List.mem_cons_self, hb⟩
      · obtain ⟨b', hb', h'⟩ := h2 c hc
        exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

theorem list_filter [EM] {α : Type u} (P : α → Prop) (L : List α) :
    ∃ M : List α, ∀ a, a ∈ M ↔ a ∈ L ∧ P a := by
  induction L with
  | nil => exact ⟨[], fun a => ⟨fun h => (List.not_mem_nil h).elim, fun h => (List.not_mem_nil h.1).elim⟩⟩
  | cons b L ih =>
    obtain ⟨M, hM⟩ := ih
    rcases em (P b) with hb | hb
    · refine ⟨b :: M, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨List.mem_cons_self, hb⟩
        · exact ⟨List.mem_cons_of_mem _ ((hM a).1 h).1, ((hM a).1 h).2⟩
      · rcases List.mem_cons.1 h.1 with e | h'
        · exact e ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((hM a).2 ⟨h', h.2⟩)
    · refine ⟨M, fun a => ⟨fun h => ⟨List.mem_cons_of_mem _ ((hM a).1 h).1, ((hM a).1 h).2⟩, fun h => ?_⟩⟩
      rcases List.mem_cons.1 h.1 with e | h'
      · exact (hb (e ▸ h.2)).elim
      · exact (hM a).2 ⟨h', h.2⟩

end Lists

variable {R : Type} [RealField R]

section Basic

variable {X : Type u} [MetricSpace R X]

theorem dist_nn (x y : X) : (0 : R) ≤ dist x y := by
  have h := dist_triangle (R := R) x y x
  rw [dist_self, dist_comm y x] at h
  rcases RealField.le_total (0 : R) (dist x y) with h' | h'
  · exact h'
  · lin [h, h']

theorem ball_open (x : X) (ε : R) : IsOpen R fun y => dist x y < ε := fun y hy =>
  ⟨ε - dist x y, pos_of_lt hy, fun z hz => by slin hz [dist_triangle x y z]⟩

theorem ball_self (x : X) {ε : R} (h : 0 < ε) : dist x x < ε := by rw [dist_self]; exact h

/-- A closed set contains every point that it approximates. -/
theorem mem_of_closed [EM] {C : X → Prop} (hC : IsClosed R C) (x : X)
    (h : ∀ ε : R, 0 < ε → ∃ y, C y ∧ dist x y < ε) : C x := by_contra fun hx => by
  obtain ⟨ε, hε, h'⟩ := hC x hx
  obtain ⟨y, hy, hd⟩ := h ε hε
  exact h' y hd hy

theorem closed_of [EM] {C : X → Prop}
    (h : ∀ x, (∀ ε : R, 0 < ε → ∃ y, C y ∧ dist x y < ε) → C x) : IsClosed R C := fun x hx =>
  by_contra fun hc => hx <| h x fun ε hε => by_contra fun hy =>
    hc ⟨ε, hε, fun y hd hCy => hy ⟨y, hCy, hd⟩⟩

theorem compact_net {A : X → Prop} (hA : IsCompact R A) {ε : R} (hε : 0 < ε) :
    ∃ L : List X, (∀ y, y ∈ L → A y) ∧ ∀ x, A x → ∃ y, y ∈ L ∧ dist x y < ε := by
  obtain ⟨L, hL, hc⟩ := hA (fun U => ∃ y, A y ∧ U = fun x => dist y x < ε)
    (fun U ⟨y, _, e⟩ => e ▸ ball_open y ε) (fun x hx => ⟨_, ⟨x, hx, rfl⟩, ball_self x hε⟩)
  obtain ⟨M, h1, h2⟩ := list_choice (fun U y => A y ∧ U = fun x => dist y x < ε) L hL
  refine ⟨M, fun y hy => (h1 y hy).elim fun _ h => h.2.1, fun x hx => ?_⟩
  obtain ⟨U, hU, hUx⟩ := hc x hx
  obtain ⟨y, hy, _, rfl⟩ := h2 U hU
  exact ⟨y, hy, by rw [dist_comm]; exact hUx⟩

theorem compact_subtype {A : X → Prop} (hA : IsCompact R A) : CompactSpace R {x // A x} := by
  intro 𝒱 ho hc
  obtain ⟨L, hL, hcL⟩ := hA (fun W => IsOpen R W ∧ ∃ V, 𝒱 V ∧ ∀ a : {x // A x}, W a.1 → V a)
    (fun W h => h.1) fun x hx => by
      obtain ⟨V, hV, hx'⟩ := hc ⟨x, hx⟩ trivial
      obtain ⟨ε, hε, h⟩ := ho V hV _ hx'
      exact ⟨fun y => dist x y < ε, ⟨ball_open x ε, V, hV, fun a ha => h a ha⟩, ball_self x hε⟩
  obtain ⟨M, h1, h2⟩ := list_choice (fun W V => 𝒱 V ∧ ∀ a : {x // A x}, W a.1 → V a) L
    fun W hW => (hL W hW).2
  refine ⟨M, fun V hV => (h1 V hV).elim fun _ h => h.2.1, fun x _ => ?_⟩
  obtain ⟨W, hW, hx⟩ := hcL x.1 x.2
  obtain ⟨V, hV, _, h⟩ := h2 W hW
  exact ⟨V, hV, h x hx⟩

theorem compact_of_closed [EM] (hX : CompactSpace R X) {C : X → Prop} (hC : IsClosed R C) :
    IsCompact R C := by
  intro 𝒰 ho hc
  obtain ⟨L, hL, hcL⟩ := hX (fun U => 𝒰 U ∨ U = fun x => ¬ C x)
    (fun U h => h.elim (ho U) fun e => e ▸ hC) fun x _ => (em (C x)).elim
      (fun hx => (hc x hx).elim fun U h => ⟨U, .inl h.1, h.2⟩) fun hx => ⟨_, .inr rfl, hx⟩
  obtain ⟨M, hM⟩ := list_filter 𝒰 L
  refine ⟨M, fun U hU => ((hM U).1 hU).2, fun x hx => ?_⟩
  obtain ⟨U, hU, hUx⟩ := hcL x trivial
  rcases hL U hU with h | rfl
  · exact ⟨U, (hM U).2 ⟨hU, h⟩, hUx⟩
  · exact (hUx hx).elim

theorem compact_image {Y : Type v} [MetricSpace R Y] (hX : CompactSpace R X) (f : X → Y)
    (hf : ∀ x y, (dist (f x) (f y) : R) ≤ dist x y) : IsCompact R fun y => ∃ x, y = f x := by
  intro 𝒰 ho hc
  obtain ⟨L, hL, hcL⟩ := hX (fun V => ∃ U, 𝒰 U ∧ V = fun x => U (f x))
    (fun V ⟨U, hU, e⟩ => e ▸ fun x hx => (ho U hU _ hx).elim fun ε h =>
      ⟨ε, h.1, fun y hy => h.2 _ (lt_of_le_of_lt' (hf x y) hy)⟩)
    fun x _ => (hc (f x) ⟨x, rfl⟩).elim fun U h => ⟨_, ⟨U, h.1, rfl⟩, h.2⟩
  obtain ⟨M, h1, h2⟩ := list_choice (fun V U => 𝒰 U ∧ V = fun x => U (f x)) L hL
  refine ⟨M, fun U hU => (h1 U hU).elim fun _ h => h.2.1, fun y ⟨x, e⟩ => ?_⟩
  obtain ⟨V, hV, hx⟩ := hcL x trivial
  obtain ⟨U, hU, _, rfl⟩ := h2 V hV
  exact ⟨U, hU, e ▸ hx⟩

end Basic

section Products

variable {X Y : Type u}

/-- The sum metric on a product. -/
instance prodMetric [MetricSpace R X] [MetricSpace R Y] : MetricSpace R (X × Y) where
  dist p q := dist p.1 q.1 + dist p.2 q.2
  dist_self p := by rw [dist_self, dist_self]; ring
  eq_of_dist_eq_zero p q h := by
    have h1 := dist_nn (R := R) p.1 q.1
    have h2 := dist_nn (R := R) p.2 q.2
    have e1 : (dist p.1 q.1 : R) = 0 := RealField.le_antisymm _ _ (by rw [← h]; lin [h2]) h1
    have e2 : (dist p.2 q.2 : R) = 0 := RealField.le_antisymm _ _ (by rw [← h]; lin [h1]) h2
    exact Prod.ext (eq_of_dist_eq_zero _ _ e1) (eq_of_dist_eq_zero _ _ e2)
  dist_comm p q := by rw [dist_comm p.1, dist_comm p.2]
  dist_triangle p q s := by lin [dist_triangle p.1 q.1 s.1, dist_triangle p.2 q.2 s.2]

theorem compact_prod [EM] [MetricSpace R X] [MetricSpace R Y] (hX : CompactSpace R X)
    (hY : CompactSpace R Y) : CompactSpace R (X × Y) := by
  intro 𝒰 ho hc
  -- a neighbourhood of each slice `{x} × Y` is finitely covered
  have slice : ∀ x : X, ∃ ε : R, 0 < ε ∧ ∃ M : List (X × Y → Prop), (∀ U, U ∈ M → 𝒰 U) ∧
      ∀ x', dist x x' < ε → ∀ y, ∃ U, U ∈ M ∧ U (x', y) := by
    intro x
    obtain ⟨L, hL, hcL⟩ := hY (fun V => IsOpen R V ∧ ∃ ε : R, 0 < ε ∧ ∃ U, 𝒰 U ∧
        ∀ x', dist x x' < ε → ∀ y, V y → U (x', y)) (fun V h => h.1) fun y _ => by
      obtain ⟨U, hU, hxy⟩ := hc (x, y) trivial
      obtain ⟨ε, hε, h⟩ := ho U hU _ hxy
      obtain ⟨δ, hδ, rfl⟩ := halve hε
      exact ⟨fun z => dist y z < δ, ⟨ball_open y δ, δ, hδ, U, hU, fun x' hx' z hz => h _
        (show dist x x' + dist y z < δ + δ by slin hx' [le_of_lt' hz])⟩, ball_self y hδ⟩
    have key : ∀ L : List (Y → Prop), (∀ V, V ∈ L → ∃ ε : R, 0 < ε ∧ ∃ U, 𝒰 U ∧
        ∀ x', dist x x' < ε → ∀ y, V y → U (x', y)) → ∃ ε : R, 0 < ε ∧
        ∃ M : List (X × Y → Prop), (∀ U, U ∈ M → 𝒰 U) ∧
        ∀ x', dist x x' < ε → ∀ y, (∃ V, V ∈ L ∧ V y) → ∃ U, U ∈ M ∧ U (x', y) := by
      intro L
      induction L with
      | nil => exact fun _ => ⟨1, zero_lt_one', [], fun U h => (List.not_mem_nil h).elim,
          fun _ _ y ⟨V, h, _⟩ => (List.not_mem_nil h).elim⟩
      | cons V L ih =>
        intro h
        obtain ⟨ε₁, h₁, M, hM, hM'⟩ := ih fun V hV => h V (List.mem_cons_of_mem _ hV)
        obtain ⟨ε₂, h₂, U, hU, hU'⟩ := h V List.mem_cons_self
        obtain ⟨ε, hε, l₁, l₂⟩ := exists_min h₁ h₂
        refine ⟨ε, hε, U :: M, fun W hW => ?_, fun x' hx' y ⟨W, hW, hy⟩ => ?_⟩
        · rcases List.mem_cons.1 hW with rfl | hW
          · exact hU
          · exact hM W hW
        · rcases List.mem_cons.1 hW with rfl | hW
          · exact ⟨U, List.mem_cons_self, hU' x' (lt_of_lt_of_le' hx' l₂) y hy⟩
          · obtain ⟨W', h1, h2⟩ := hM' x' (lt_of_lt_of_le' hx' l₁) y ⟨W, hW, hy⟩
            exact ⟨W', List.mem_cons_of_mem _ h1, h2⟩
    obtain ⟨ε, hε, M, hM, hM'⟩ := key L fun V hV => (hL V hV).2
    exact ⟨ε, hε, M, hM, fun x' hx' y => hM' x' hx' y (hcL y trivial)⟩
  obtain ⟨L, hL, hcL⟩ := hX (fun W => IsOpen R W ∧ ∃ M : List (X × Y → Prop), (∀ U, U ∈ M → 𝒰 U) ∧
      ∀ x', W x' → ∀ y, ∃ U, U ∈ M ∧ U (x', y)) (fun W h => h.1) fun x _ => by
    obtain ⟨ε, hε, M, hM⟩ := slice x
    exact ⟨_, ⟨ball_open x ε, M, hM⟩, ball_self x hε⟩
  have key : ∀ L : List (X → Prop), (∀ W, W ∈ L → ∃ M : List (X × Y → Prop), (∀ U, U ∈ M → 𝒰 U) ∧
      ∀ x', W x' → ∀ y, ∃ U, U ∈ M ∧ U (x', y)) → ∃ M : List (X × Y → Prop), (∀ U, U ∈ M → 𝒰 U) ∧
      ∀ x', (∃ W, W ∈ L ∧ W x') → ∀ y, ∃ U, U ∈ M ∧ U (x', y) := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨[], fun U h => (List.not_mem_nil h).elim,
        fun _ ⟨V, h, _⟩ => (List.not_mem_nil h).elim⟩
    | cons W L ih =>
      intro h
      obtain ⟨M, hM, hM'⟩ := ih fun W hW => h W (List.mem_cons_of_mem _ hW)
      obtain ⟨M₂, h₂, h₂'⟩ := h W List.mem_cons_self
      refine ⟨M₂ ++ M, fun U hU => (List.mem_append.1 hU).elim (h₂ U) (hM U), fun x' ⟨V, hV, hx⟩ y => ?_⟩
      rcases List.mem_cons.1 hV with rfl | hV
      · obtain ⟨U, h1, h2⟩ := h₂' x' hx y
        exact ⟨U, List.mem_append.2 (.inl h1), h2⟩
      · obtain ⟨U, h1, h2⟩ := hM' x' ⟨V, hV, hx⟩ y
        exact ⟨U, List.mem_append.2 (.inr h1), h2⟩
  obtain ⟨M, hM, hM'⟩ := key L fun W hW => (hL W hW).2
  exact ⟨M, hM, fun p _ => hM' p.1 (hcL p.1 trivial) p.2⟩

end Products

end MazurZF
