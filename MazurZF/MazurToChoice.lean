import MazurZF.Topology

/-!
# Mazur's theorem gives choice functions for compact metric spaces

The pieces `2⁻ⁿ jₙ(Kₙ)` together with `0` form a compact subset of `ℓ^∞(⊔ Kₙ)`.  A suitable point of its
closed convex hull has exactly one zero in each `Kₙ`.
-/

namespace MazurZF

universe u

open MetricSpace

variable {R : Type} [RealField R] [EM] [UC.{0}]

/-! ### The Banach space of bounded functions -/

variable (R) in
def Linf (S : Type u) : Type u := {f : S → R // ∃ b, ∀ s, abs (f s) ≤ b}

namespace Linf

variable {S : Type u}

theorem bdd (f : Linf R S) : ∃ b : R, ∀ x, (x = 0 ∨ ∃ s, x = abs (f.1 s)) → x ≤ b := by
  obtain ⟨b, hb⟩ := f.2
  refine ⟨abs b, fun x hx => ?_⟩
  rcases hx with rfl | ⟨s, rfl⟩
  · exact abs_nn b
  · exact le_tr (hb s) (le_abs b)

def nrm (f : Linf R S) : R := sup (fun x => x = 0 ∨ ∃ s, x = abs (f.1 s)) ⟨0, .inl rfl⟩ f.bdd

theorem abs_le_nrm (f : Linf R S) (s : S) : abs (f.1 s) ≤ f.nrm := le_sup (.inr ⟨s, rfl⟩)
theorem nrm_nn (f : Linf R S) : 0 ≤ f.nrm := le_sup (.inl rfl)
theorem nrm_le {f : Linf R S} {c : R} (hc : 0 ≤ c) (h : ∀ s, abs (f.1 s) ≤ c) : f.nrm ≤ c :=
  sup_le fun x hx => by
    rcases hx with rfl | ⟨s, rfl⟩
    · exact hc
    · exact h s

instance : Add (Linf R S) := ⟨fun f g => ⟨fun s => f.1 s + g.1 s, by
  obtain ⟨a, ha⟩ := f.2
  obtain ⟨b, hb⟩ := g.2
  exact ⟨a + b, fun s => le_tr (abs_add _ _) (by lin [ha s, hb s])⟩⟩⟩
instance : Zero (Linf R S) := ⟨⟨fun _ => 0, 0, fun _ => by rw [abs_of_nn (le_rfl' _)]; exact le_rfl' _⟩⟩
instance : Neg (Linf R S) := ⟨fun f => ⟨fun s => -f.1 s, by
  obtain ⟨a, ha⟩ := f.2
  exact ⟨a, fun s => by rw [abs_neg]; exact ha s⟩⟩⟩
instance : SMul R (Linf R S) := ⟨fun c f => ⟨fun s => c * f.1 s, by
  obtain ⟨a, ha⟩ := f.2
  refine ⟨abs c * a, fun s => ?_⟩
  have h := mul_le (abs_nn c) (ha s)
  rcases RealField.le_total 0 c with hc | hc
  · rw [abs_mul hc]; rwa [abs_of_nn hc] at h ⊢
  · have hc' : 0 ≤ -c := by lin [hc]
    rw [← abs_neg (c * f.1 s), show -(c * f.1 s) = -c * f.1 s by ring, abs_mul hc']
    rwa [← abs_neg c, abs_of_nn hc'] at h ⊢⟩⟩

theorem ext {f g : Linf R S} (h : ∀ s, f.1 s = g.1 s) : f = g := Subtype.ext (funext h)

theorem eq_of_close {a b : R} (h : ∀ ε : R, 0 < ε → abs (a - b) ≤ ε) : a = b := by
  have : a - b = 0 := eq_zero_of_abs (le_of_forall_pos fun ε hε => by lin [h ε hε])
  calc a = (a - b) + b := by ring
    _ = b := by rw [this]; ring

theorem complete (s : Nat → Linf R S)
    (hs : ∀ ε : R, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → nrm (s m + -s n) < ε) :
    ∃ x : Linf R S, ∀ ε : R, 0 < ε → ∃ N, ∀ n, N ≤ n → nrm (s n + -x) < ε := by
  have hp : ∀ (m n : Nat) (i : S), abs ((s m).1 i - (s n).1 i) ≤ nrm (s m + -s n) := fun m n i => by
    rw [show (s m).1 i - (s n).1 i = (s m).1 i + -(s n).1 i by ring]
    exact abs_le_nrm (s m + -s n) i
  have hl : ∀ i, ∃ x : R, (∀ ε : R, 0 < ε → ∃ N, ∀ n, N ≤ n → abs ((s n).1 i - x) ≤ ε) ∧
      ∀ y : R, (∀ ε : R, 0 < ε → ∃ N, ∀ n, N ≤ n → abs ((s n).1 i - y) ≤ ε) → y = x := by
    intro i
    obtain ⟨x, hx⟩ := exists_limit (fun n => (s n).1 i) fun ε hε => (hs ε hε).elim fun N h =>
      ⟨N, fun m n hm hn => le_tr (le_abs _) (le_tr (hp m n i) (le_of_lt' (h m n hm hn)))⟩
    refine ⟨x, hx, fun y hy => eq_of_close fun ε hε => ?_⟩
    obtain ⟨δ, hδ, rfl⟩ := halve hε
    obtain ⟨N, hN⟩ := hx δ hδ
    obtain ⟨M, hM⟩ := hy δ hδ
    have h1 := hN _ (Nat.le_max_left N M)
    have h2 := hM _ (Nat.le_max_right N M)
    exact abs_le (by lin [h1, h2, le_abs ((s (max N M)).1 i - x), neg_le_abs ((s (max N M)).1 i - y)])
      (by lin [h1, h2, neg_le_abs ((s (max N M)).1 i - x), le_abs ((s (max N M)).1 i - y)])
  have hg : ∀ ε : R, 0 < ε → ∃ N, ∀ n, N ≤ n → ∀ i, abs ((s n).1 i - (the _ (hl i)).1) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun n hn i => le_of_forall_pos fun δ hδ => ?_⟩
    obtain ⟨M, hM⟩ := (the _ (hl i)).2 δ hδ
    have h1 := hM _ (Nat.le_max_left M N)
    have h2 := le_tr (hp n _ i) (le_of_lt' (hN n _ hn (Nat.le_max_right M N)))
    have h3 := abs_add ((s n).1 i - (s (max M N)).1 i) ((s (max M N)).1 i - (the _ (hl i)).1)
    rw [show (s n).1 i - (s (max M N)).1 i + ((s (max M N)).1 i - (the _ (hl i)).1)
      = (s n).1 i - (the _ (hl i)).1 by ring] at h3
    lin [h1, h2, h3]
  refine ⟨⟨fun i => (the _ (hl i)).1, ?_⟩, fun ε hε => ?_⟩
  · obtain ⟨N, hN⟩ := hg 1 zero_lt_one'
    obtain ⟨b, hb⟩ := (s N).2
    refine ⟨b + 1, fun i => ?_⟩
    have h1 := hN N (Nat.le_refl _) i
    have h2 := hb i
    exact abs_le (by lin [h1, h2, neg_le_abs ((s N).1 i - (the _ (hl i)).1), le_abs ((s N).1 i)])
      (by lin [h1, h2, le_abs ((s N).1 i - (the _ (hl i)).1), neg_le_abs ((s N).1 i)])
  · obtain ⟨δ, hδ, rfl⟩ := halve hε
    obtain ⟨N, hN⟩ := hg δ hδ
    refine ⟨N, fun n hn => lt_of_le_of_lt' (nrm_le (le_of_lt' hδ) fun i => ?_) (show δ < δ + δ by slin hδ [])⟩
    show abs ((s n).1 i + -(the _ (hl i)).1) ≤ δ
    rw [show (s n).1 i + -(the _ (hl i)).1 = (s n).1 i - (the _ (hl i)).1 by ring]
    exact hN n hn i

instance : BanachSpace R (Linf R S) where
  add_assoc f g h := ext fun s => show f.1 s + g.1 s + h.1 s = f.1 s + (g.1 s + h.1 s) by ring
  add_comm f g := ext fun s => show f.1 s + g.1 s = g.1 s + f.1 s by ring
  zero_add f := ext fun s => show 0 + f.1 s = f.1 s by ring
  neg_add_cancel f := ext fun s => show -f.1 s + f.1 s = 0 by ring
  one_smul f := ext fun s => show 1 * f.1 s = f.1 s by ring
  mul_smul a b f := ext fun s => show a * b * f.1 s = a * (b * f.1 s) by ring
  smul_add a f g := ext fun s => show a * (f.1 s + g.1 s) = a * f.1 s + a * g.1 s by ring
  add_smul a b f := ext fun s => show (a + b) * f.1 s = a * f.1 s + b * f.1 s by ring
  norm := nrm
  norm_smul a f ha := by
    apply RealField.le_antisymm
    · refine nrm_le (nn_mul ha f.nrm_nn) fun s => ?_
      show abs (a * f.1 s) ≤ _
      rw [abs_mul ha]
      exact mul_le ha (abs_le_nrm f s)
    · rcases em (a ≤ 0) with h | h
      · have : a = 0 := RealField.le_antisymm _ _ h ha
        rw [this, show (0 : R) * nrm f = 0 by ring]
        exact nrm_nn _
      · obtain ⟨b, hb, hb0⟩ := exists_inv_pos (show 0 < a from h)
        have hb0 := le_of_lt' hb0
        have h1 : nrm f ≤ b * nrm (a • f) := nrm_le (nn_mul hb0 (nrm_nn _)) fun s => by
          have h2 := mul_le hb0 (abs_le_nrm (a • f) s)
          rwa [show (a • f).1 s = a * f.1 s from rfl, abs_mul ha,
            show b * (a * abs (f.1 s)) = (a * b) * abs (f.1 s) by ring, hb,
            show (1 : R) * abs (f.1 s) = abs (f.1 s) by ring] at h2
        have h2 := mul_le ha h1
        rwa [show a * (b * nrm (a • f)) = (a * b) * nrm (a • f) by ring, hb,
          show (1 : R) * nrm (a • f) = nrm (a • f) by ring] at h2
  norm_neg f := by
    have h : ∀ g : Linf R S, nrm (-g) ≤ nrm g := fun g => nrm_le g.nrm_nn fun s => by
      show abs (-g.1 s) ≤ _
      rw [abs_neg]; exact abs_le_nrm g s
    refine RealField.le_antisymm _ _ (h f) ?_
    have h2 := h (-f)
    rwa [show - -f = f from ext fun s => show - -f.1 s = f.1 s by ring] at h2
  norm_add_le f g := nrm_le (nn_add f.nrm_nn g.nrm_nn) fun s =>
    le_tr (abs_add _ _) (by lin [abs_le_nrm f s, abs_le_nrm g s])
  eq_zero_of_norm_eq_zero f h := ext fun s => eq_zero_of_abs (h ▸ abs_le_nrm f s)
  complete := complete

theorem abs_sub_le_dist (f g : Linf R S) (s : S) : abs (f.1 s - g.1 s) ≤ dist f g := by
  rw [show f.1 s - g.1 s = f.1 s + -g.1 s by ring]
  exact abs_le_nrm (f + -g) s

theorem dist_le {f g : Linf R S} {c : R} (hc : 0 ≤ c) (h : ∀ s, abs (f.1 s - g.1 s) ≤ c) :
    dist f g ≤ c := nrm_le hc fun s => by
  show abs (f.1 s + -g.1 s) ≤ c
  rw [show f.1 s + -g.1 s = f.1 s - g.1 s by ring]
  exact h s

end Linf

/-! ### The hull contains what we need -/

section Hull

variable {E : Type u} [BanachSpace R E]

omit [EM] [UC.{0}] in
theorem subset_hull {A : E → Prop} {x : E} (h : A x) : ClosedConvexHull R A x := fun _ _ _ hA => hA x h

omit [EM] [UC.{0}] in
theorem hull_convex (A : E → Prop) : IsConvex R (ClosedConvexHull R A) :=
  fun x y hx hy t h0 h1 C hC hC' hA => hC' x y (hx C hC hC' hA) (hy C hC hC' hA) t h0 h1

omit [UC.{0}] in
theorem hull_closed (A : E → Prop) : IsClosed R (ClosedConvexHull R A) :=
  closed_of fun x h C hC hC' hA => mem_of_closed hC x fun ε hε => (h ε hε).elim fun y hy =>
    ⟨y, hy.1 C hC hC' hA, hy.2⟩

end Hull

section Construction

variable {K : Nat → Type u} [∀ n, MetricSpace R (K n)]

/-- `2⁻ⁿ min(d(·, x), 1)` on `Kₙ`, extended by zero. -/
def phi (n : Nat) (x : K n) : (Σ n, K n) → R := fun p =>
  if h : p.1 = n then r n * cut (dist (h ▸ p.2 : K n) x) else 0

theorem phi_same (n : Nat) (x s : K n) : (phi n x ⟨n, s⟩ : R) = r n * cut (dist s x) := dif_pos rfl
theorem phi_ne {m n : Nat} (h : m ≠ n) (x : K n) (s : K m) : (phi n x ⟨m, s⟩ : R) = 0 := dif_neg h

theorem phi_bounds (n : Nat) (x : K n) (p : Σ n, K n) : (0 : R) ≤ phi n x p ∧ (phi n x p : R) ≤ r n := by
  obtain ⟨m, s⟩ := p
  rcases em (m = n) with rfl | h
  · rw [phi_same]
    refine ⟨nn_mul (r_nn m) (cut_nn (dist_nn _ _)), ?_⟩
    have := mul_le (r_nn (R := R) m) (cut_le_one (dist s x))
    rwa [show (r m : R) * 1 = r m by ring] at this
  · rw [phi_ne h]; exact ⟨le_rfl' _, r_nn n⟩

theorem phi_lip (n : Nat) (x y : K n) (p : Σ n, K n) : (phi n x p : R) ≤ phi n y p + dist x y := by
  obtain ⟨m, s⟩ := p
  rcases em (m = n) with rfl | h
  · rw [phi_same, phi_same]
    have h1 : cut (dist s x) ≤ cut (dist s y) + (dist x y : R) := cut_lip (dist_nn _ _) (by
      rw [dist_comm x y]; exact dist_triangle s y x)
    have h2 := mul_le (r_nn (R := R) m) h1
    have h3 := nn_mul (nn_of_le (r_le_one (R := R) m)) (dist_nn (R := R) x y)
    exact le_of_nn (nn_add (nn_of_le h2) h3) (by ring)
  · rw [phi_ne h, phi_ne h]; lin [dist_nn x y]

def phiE (n : Nat) (x : K n) : Linf R (Σ n, K n) :=
  ⟨phi n x, r n, fun p => by rw [abs_of_nn (phi_bounds n x p).1]; exact (phi_bounds n x p).2⟩

/-- The compact set `{0} ∪ ⋃ 2⁻ⁿ jₙ(Kₙ)`. -/
def pieces (e : Linf R (Σ n, K n)) : Prop := e = 0 ∨ ∃ n x, e = phiE n x

theorem pieces_compact (hK : ∀ n, CompactSpace R (K n)) :
    IsCompact R (pieces : Linf R (Σ n, K n) → Prop) := by
  intro 𝒰 ho hc
  obtain ⟨U₀, hU₀, h0⟩ := hc 0 (.inl rfl)
  obtain ⟨ε, hε, hb⟩ := ho U₀ hU₀ 0 h0
  obtain ⟨N, hN⟩ := exists_r_lt hε
  have key : ∀ N, ∃ L : List (Linf R (Σ n, K n) → Prop), (∀ U, U ∈ L → 𝒰 U) ∧
      ∀ n, n < N → ∀ x : K n, ∃ U, U ∈ L ∧ U (phiE n x) := by
    intro N
    induction N with
    | zero => exact ⟨[], fun U h => (List.not_mem_nil h).elim, fun n hn => (Nat.not_lt_zero n hn).elim⟩
    | succ N ih =>
      obtain ⟨L, hL, hcL⟩ := ih
      obtain ⟨M, hM, hcM⟩ := compact_image (hK N) (phiE (R := R) N) (fun x y =>
        Linf.dist_le (dist_nn _ _) fun p => abs_le (by
          show phi N x p - phi N y p ≤ _
          lin [phi_lip (R := R) N x y p]) (by
          show -(phi N x p - phi N y p) ≤ _
          have := phi_lip (R := R) N y x p
          rw [dist_comm y x] at this
          lin [this])) 𝒰 ho fun e ⟨x, hx⟩ => hc e (.inr ⟨N, x, hx⟩)
      refine ⟨M ++ L, fun U hU => (List.mem_append.1 hU).elim (hM U) (hL U), fun n hn x => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
      · obtain ⟨U, h1, h2⟩ := hcL n h x
        exact ⟨U, List.mem_append.2 (.inr h1), h2⟩
      · obtain ⟨U, h1, h2⟩ := hcM _ ⟨x, rfl⟩
        exact ⟨U, List.mem_append.2 (.inl h1), h2⟩
  obtain ⟨L, hL, hcL⟩ := key N
  refine ⟨U₀ :: L, fun U hU => ?_, fun e he => ?_⟩
  · rcases List.mem_cons.1 hU with rfl | hU
    · exact hU₀
    · exact hL U hU
  · rcases he with rfl | ⟨n, x, rfl⟩
    · exact ⟨U₀, List.mem_cons_self, h0⟩
    · rcases Nat.lt_or_ge n N with h | h
      · obtain ⟨U, h1, h2⟩ := hcL n h x
        exact ⟨U, List.mem_cons_of_mem _ h1, h2⟩
      · refine ⟨U₀, List.mem_cons_self, hb _ (lt_of_le_of_lt' (Linf.dist_le (r_nn n) fun p => ?_) (hN n h))⟩
        show abs (0 - phi n x p) ≤ _
        exact abs_le (by lin [(phi_bounds (R := R) n x p).1, r_nn (R := R) n])
          (by lin [(phi_bounds (R := R) n x p).2])

/-- The defect of `c` on `Kₙ` from the function with zero `x`. -/
def defect (c : Linf R (Σ n, K n)) (n : Nat) (x s : K n) : R :=
  c.1 ⟨n, s⟩ - r (n + 1) * phi n x ⟨n, s⟩

/-- For each `m`, the hull contains a point with the right restriction to `Kₙ` for all `n < m`. -/
theorem exists_partial (hne : ∀ n, Nonempty (K n)) (m : Nat) : ∃ c : Linf R (Σ n, K n),
    (∀ y, pieces y → ClosedConvexHull R pieces (c + (r m : R) • y)) ∧
    (∀ n, n < m → ∃ x : K n, ∀ s, defect c n x s = 0) ∧ ∀ n, m ≤ n → ∀ s : K n, c.1 ⟨n, s⟩ = 0 := by
  induction m with
  | zero =>
    refine ⟨0, fun y hy => ?_, fun n hn => (Nat.not_lt_zero n hn).elim, fun _ _ _ => rfl⟩
    rw [show (0 : Linf R (Σ n, K n)) + (r 0 : R) • y = y from Linf.ext fun s =>
      show 0 + 1 * y.1 s = y.1 s by ring]
    exact subset_hull hy
  | succ m ih =>
    obtain ⟨c, h1, h2, h3⟩ := ih
    obtain ⟨x⟩ := hne m
    refine ⟨c + (r (m + 1) : R) • phiE m x, fun y hy => ?_, fun n hn => ?_, fun n hn s => ?_⟩
    · have hh : (1 : R) + -half = half := by rw [← half_add (R := R)]; ring
      have h := hull_convex pieces _ _ (h1 _ (.inr ⟨m, x, rfl⟩)) (h1 y hy) half (le_of_lt' half_pos)
        (by rw [← half_add (R := R)]; lin [le_of_lt' (half_pos (R := R))])
      rw [hh] at h
      refine cast (congrArg _ (Linf.ext fun s => ?_)) h
      show half * (c.1 s + r m * phi m x s) + half * (c.1 s + r m * y.1 s)
        = c.1 s + half * r m * phi m x s + half * r m * y.1 s
      calc _ = (half + half) * c.1 s + half * r m * phi m x s + half * r m * y.1 s := by ring
        _ = _ := by rw [half_add]; ring
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
      · obtain ⟨x', hx'⟩ := h2 n h
        refine ⟨x', fun s => ?_⟩
        show c.1 ⟨n, s⟩ + r (m + 1) * phi m x ⟨n, s⟩ - _ = 0
        rw [phi_ne (Nat.ne_of_lt h)]
        refine Eq.trans ?_ (hx' s)
        unfold defect; ring
      · refine ⟨x, fun s => ?_⟩
        show c.1 ⟨n, s⟩ + r (n + 1) * phi n x ⟨n, s⟩ - _ = 0
        rw [h3 n (Nat.le_refl _)]; ring
    · show c.1 ⟨n, s⟩ + r (m + 1) * phi m x ⟨n, s⟩ = 0
      rw [h3 n (Nat.le_of_succ_le hn), phi_ne (Nat.ne_of_gt hn)]; ring

/-- `c` stays away from all functions with a zero in `Kₙ`. -/
def Away (n : Nat) (c : Linf R (Σ n, K n)) : Prop :=
  ∃ δ : R, 0 < δ ∧ ∀ x : K n, ∃ s, δ < abs (defect c n x s)

theorem away_open (n : Nat) : IsOpen R (Away n : Linf R (Σ n, K n) → Prop) := by
  rintro c ⟨ε, hε, h⟩
  obtain ⟨δ, hδ, rfl⟩ := halve hε
  refine ⟨δ, hδ, fun c' hc' => ⟨δ, hδ, fun x => ?_⟩⟩
  obtain ⟨s, hs⟩ := h x
  refine ⟨s, ?_⟩
  have h1 := Linf.abs_sub_le_dist c c' ⟨n, s⟩
  have h2 := abs_add (defect c' n x s) (c.1 ⟨n, s⟩ - c'.1 ⟨n, s⟩)
  rw [show defect c' n x s + (c.1 ⟨n, s⟩ - c'.1 ⟨n, s⟩) = defect c n x s by unfold defect; ring] at h2
  slin hs [h1, h2, le_of_lt' hc']

theorem away_of (hK : ∀ n, CompactSpace R (K n)) (n : Nat) (c : Linf R (Σ n, K n))
    (h : ∀ x : K n, ∃ s, defect c n x s ≠ 0) : Away n c := by
  obtain ⟨L, hL, hcL⟩ := hK n (fun V => ∃ δ : R, 0 < δ ∧ V = fun x => ∃ s, δ < abs (defect c n x s))
    (by
      rintro V ⟨δ, _, rfl⟩ x ⟨s, hs⟩
      refine ⟨_, pos_of_lt hs, fun y hy => ⟨s, ?_⟩⟩
      have hl : ∀ x y : K n, r (n + 1) * phi n x ⟨n, s⟩ - r (n + 1) * phi n y ⟨n, s⟩ ≤ (dist x y : R) :=
        fun x y => by
          have h1 := mul_le (r_nn (R := R) (n + 1)) (phi_lip (R := R) n x y ⟨n, s⟩)
          have h2 := nn_mul (nn_of_le (r_le_one (R := R) (n + 1))) (dist_nn (R := R) x y)
          exact le_of_nn (nn_add (nn_of_le h1) h2) (by ring)
      have h1 : abs (r (n + 1) * phi n y ⟨n, s⟩ - r (n + 1) * phi n x ⟨n, s⟩) ≤ (dist x y : R) :=
        abs_le (by rw [dist_comm x y]; exact hl y x) (by lin [hl x y])
      have h2 := abs_add (defect c n y s) (r (n + 1) * phi n y ⟨n, s⟩ - r (n + 1) * phi n x ⟨n, s⟩)
      rw [show defect c n y s + (r (n + 1) * phi n y ⟨n, s⟩ - r (n + 1) * phi n x ⟨n, s⟩)
        = defect c n x s by unfold defect; ring] at h2
      slin hy [h1, h2])
    (by
      intro x _
      obtain ⟨s, hs⟩ := h x
      obtain ⟨δ, hδ, e⟩ := halve (show 0 < abs (defect c n x s) from fun h => hs (eq_zero_of_abs h))
      exact ⟨_, ⟨δ, hδ, rfl⟩, s, by rw [e]; slin hδ []⟩)
  have key : ∀ L : List (K n → Prop),
      (∀ V, V ∈ L → ∃ δ : R, 0 < δ ∧ V = fun x => ∃ s, δ < abs (defect c n x s)) →
      ∃ δ : R, 0 < δ ∧ ∀ x, (∃ V, V ∈ L ∧ V x) → ∃ s, δ < abs (defect c n x s) := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨1, zero_lt_one', fun x ⟨V, h, _⟩ => (List.not_mem_nil h).elim⟩
    | cons V L ih =>
      intro h
      obtain ⟨δ₁, h₁, h₁'⟩ := ih fun V hV => h V (List.mem_cons_of_mem _ hV)
      obtain ⟨δ₂, h₂, rfl⟩ := h V List.mem_cons_self
      obtain ⟨δ, hδ, l₁, l₂⟩ := exists_min h₁ h₂
      refine ⟨δ, hδ, fun x ⟨W, hW, hx⟩ => ?_⟩
      rcases List.mem_cons.1 hW with rfl | hW
      · exact hx.elim fun s hs => ⟨s, lt_of_le_of_lt' l₂ hs⟩
      · exact (h₁' x ⟨W, hW, hx⟩).elim fun s hs => ⟨s, lt_of_le_of_lt' l₁ hs⟩
  obtain ⟨δ, hδ, h'⟩ := key L hL
  exact ⟨δ, hδ, fun x => h' x (hcL x trivial)⟩

end Construction

/-- **(1) ⇒ (2).** -/
theorem choice_of_mazur [UC.{u}] (hM : MazurTheorem.{u} R) : CompactChoice.{u} R := by
  intro K _ hK hne
  have hC : IsCompact R (ClosedConvexHull R (pieces : Linf R (Σ n, K n) → Prop)) :=
    hM _ _ (pieces_compact hK)
  have hc : ∃ c : Linf R (Σ n, K n), ∀ n, ∃ x : K n, ∀ s, defect c n x s = 0 := by
    apply by_contra
    intro hno
    obtain ⟨L, hL, hcL⟩ := hC (fun O => ∃ n, O = Away n) (fun O ⟨n, e⟩ => e ▸ away_open n) fun c _ => by
      obtain ⟨n, hn⟩ := not_forall fun h => hno ⟨c, h⟩
      exact ⟨_, ⟨n, rfl⟩, away_of hK n c fun x => not_forall fun h => hn ⟨x, h⟩⟩
    have key : ∀ L : List (Linf R (Σ n, K n) → Prop), (∀ O, O ∈ L → ∃ n, O = Away n) →
        ∃ N, ∀ O, O ∈ L → ∃ n, n < N ∧ O = Away n := by
      intro L
      induction L with
      | nil => exact fun _ => ⟨0, fun O h => (List.not_mem_nil h).elim⟩
      | cons O L ih =>
        intro h
        obtain ⟨N, hN⟩ := ih fun O hO => h O (List.mem_cons_of_mem _ hO)
        obtain ⟨n, hn⟩ := h O List.mem_cons_self
        refine ⟨max N (n + 1), fun O' hO' => ?_⟩
        rcases List.mem_cons.1 hO' with rfl | hO'
        · exact ⟨n, Nat.le_max_right N (n + 1), hn⟩
        · obtain ⟨k, hk, e⟩ := hN O' hO'
          exact ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _), e⟩
    obtain ⟨N, hN⟩ := key L hL
    obtain ⟨c, h1, h2, _⟩ := exists_partial (R := R) hne N
    have hc0 := h1 0 (.inl rfl)
    rw [show c + (r N : R) • (0 : Linf R (Σ n, K n)) = c from Linf.ext fun s =>
      show c.1 s + r N * 0 = c.1 s by ring] at hc0
    obtain ⟨O, hO, hOc⟩ := hcL c hc0
    obtain ⟨n, hn, rfl⟩ := hN O hO
    obtain ⟨x, hx⟩ := h2 n hn
    obtain ⟨δ, hδ, h⟩ := hOc
    obtain ⟨s, hs⟩ := h x
    rw [hx s, abs_of_nn (le_rfl' _)] at hs
    exact hs (le_of_lt' hδ)
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun n => (the (fun x : K n => c.1 ⟨n, x⟩ = 0) ?_).1⟩
  obtain ⟨x, hx⟩ := hc n
  have hv : ∀ s, c.1 ⟨n, s⟩ = r (n + 1) * (r n * cut (dist s x)) := fun s => by
    rw [← phi_same]
    calc c.1 ⟨n, s⟩ = defect c n x s + r (n + 1) * phi n x ⟨n, s⟩ := by unfold defect; ring
      _ = _ := by rw [hx s]; ring
  refine ⟨x, ?_, fun y hy => eq_of_dist_eq_zero (R := R) _ _ (cut_eq_zero ?_)⟩
  · rw [hv, dist_self, cut_zero]; ring
  · rw [hv] at hy
    obtain ⟨b, hb, _⟩ := exists_inv_pos (mul_pos' (r_pos (R := R) (n + 1)) (r_pos n))
    calc cut (dist y x) = (r (n + 1) * r n * b) * cut (dist y x) := by rw [hb]; ring
      _ = b * (r (n + 1) * (r n * cut (dist y x))) := by ring
      _ = 0 := by rw [hy]; ring

end MazurZF
