import MazurZF.Topology

/-!
# Choice functions for compact metric spaces give separability

For each `n` the finite `2⁻ⁿ`-nets of minimal length form a compact metric space.
-/

namespace MazurZF

universe u

open MetricSpace

/-! ### An injective coding of pairs of natural numbers -/

/-- `pair a b = 2ᵃ (2 b + 1)`. -/
def pair : Nat → Nat → Nat
  | 0, b => 2 * b + 1
  | a + 1, b => 2 * pair a b

theorem odd_ne_even (a b : Nat) : 2 * a + 1 ≠ 2 * b := fun h => by
  have h1 := congrArg (· % 2) h
  simp only [Nat.mul_add_mod, Nat.mul_mod_right] at h1
  exact absurd h1 (by decide)

theorem pair_inj : ∀ {a b a' b' : Nat}, pair a b = pair a' b' → a = a' ∧ b = b'
  | 0, b, 0, b', h => ⟨rfl, Nat.eq_of_mul_eq_mul_left (by decide) (Nat.succ.inj h)⟩
  | 0, b, a' + 1, b', h => (odd_ne_even _ _ h).elim
  | a + 1, b, 0, b', h => (odd_ne_even _ _ h.symm).elim
  | a + 1, b, a' + 1, b', h =>
    have h2 := pair_inj (Nat.eq_of_mul_eq_mul_left (by decide) h : pair a b = pair a' b')
    ⟨congrArg _ h2.1, h2.2⟩

/-! ### Finite tuples -/

/-- `K × ⋯ × K` (`n` factors). -/
def Pow (K : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => K × Pow K n

/-- The `i`-th entry of the tuple is `y`. -/
def At {K : Type u} : ∀ {n : Nat}, Pow K n → Nat → K → Prop
  | 0, _, _, _ => False
  | _ + 1, t, 0, y => y = t.1
  | _ + 1, t, i + 1, y => At (n := _) t.2 i y

theorem At_unique {K : Type u} : ∀ {n : Nat} (t : Pow K n) (i : Nat) (y z : K), At t i y → At t i z → y = z
  | 0, _, _, _, _, h, _ => h.elim
  | _ + 1, _, 0, _, _, h, h' => Eq.trans h (Eq.symm h')
  | _ + 1, t, i + 1, y, z, h, h' => At_unique (n := _) t.2 i y z h h'

theorem exists_tuple {K : Type u} (L : List K) : ∃ t : Pow K L.length, ∀ y, y ∈ L → ∃ i, At t i y := by
  induction L with
  | nil => exact ⟨PUnit.unit, fun y h => (List.not_mem_nil h).elim⟩
  | cons a L ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(a, t), fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := ht y hy
      exact ⟨i + 1, hi⟩

variable {R : Type} [RealField R] {K : Type u} [MetricSpace R K]

instance powMetric : ∀ n, MetricSpace R (Pow K n)
  | 0 =>
    { dist := fun _ _ => 0
      dist_self := fun _ => rfl
      eq_of_dist_eq_zero := fun _ _ _ => rfl
      dist_comm := fun _ _ => rfl
      dist_triangle := fun _ _ _ => by lin [] }
  | n + 1 => @prodMetric R _ K (Pow K n) _ (powMetric n)

theorem pow_compact [EM] (hK : CompactSpace R K) : ∀ n, CompactSpace R (Pow K n)
  | 0 => fun 𝒰 _ hc => (hc PUnit.unit trivial).elim fun U h =>
      ⟨[U], fun V hV => (List.mem_singleton.1 hV) ▸ h.1, fun _ _ => ⟨U, List.mem_singleton.2 rfl, h.2⟩⟩
  | n + 1 => @compact_prod R _ K (Pow K n) _ _ (powMetric n) hK (pow_compact hK n)

/-- Some entry of `t` has distance at most `ε` from `x`. -/
def Near (ε : R) (x : K) {n : Nat} (t : Pow K n) : Prop := ∃ i y, At t i y ∧ dist x y ≤ ε

theorem near_closed [EM] (ε : R) (x : K) : ∀ n, IsClosed R (Near ε x : Pow K n → Prop)
  | 0 => fun t _ => ⟨1, zero_lt_one', fun _ _ ⟨_, _, h, _⟩ => h⟩
  | n + 1 => by
    intro t ht
    have h1 : ε < dist x t.1 := fun h => ht ⟨0, t.1, rfl, h⟩
    have h2 : ¬ Near ε x (n := n) t.2 := fun ⟨i, y, h, h'⟩ => ht ⟨i + 1, y, h, h'⟩
    obtain ⟨δ, hδ, h⟩ := near_closed ε x n t.2 h2
    obtain ⟨η, hη, l1, l2⟩ := exists_min hδ (pos_of_lt h1)
    refine ⟨η, hη, fun s hs => ?_⟩
    have hs' : (dist t.1 s.1 : R) + @dist R _ (Pow K n) (powMetric n) t.2 s.2 < η := hs
    have n1 := dist_nn (R := R) t.1 s.1
    have n2 := @dist_nn R _ (Pow K n) (powMetric n) t.2 s.2
    rintro ⟨i, y, hy, hd⟩
    cases i with
    | zero =>
      have e : y = s.1 := hy
      subst e
      have h3 := dist_triangle (R := R) x s.1 t.1
      rw [dist_comm s.1 t.1] at h3
      have : (0 : R) < 0 := by slin hs' [h3, n2, l2, hd]
      exact this (le_rfl' _)
    | succ i => exact h s.2 (by slin hs' [n1, l1]) ⟨i, y, hy, hd⟩

/-- The entries of `t` form an `ε`-net. -/
def Net (ε : R) {n : Nat} (t : Pow K n) : Prop := ∀ x, Near ε x t

theorem net_closed [EM] (ε : R) (n : Nat) : IsClosed R (Net ε : Pow K n → Prop) := fun t ht => by
  obtain ⟨x, hx⟩ := not_forall ht
  obtain ⟨δ, hδ, h⟩ := near_closed ε x n t hx
  exact ⟨δ, hδ, fun s hs hN => h s hs (hN x)⟩

/-- **(2) ⇒ (3).** -/
theorem separable_of_choice [EM] [UC.{0}] (hC : CompactChoice.{u} R) : CompactSeparable.{u} R := by
  intro K _ hK
  have hk : ∀ n : Nat, ∃ k, ((∃ t : Pow K k, Net (r n : R) t) ∧ ∀ m, (∃ t : Pow K m, Net (r n : R) t) → k ≤ m) ∧
      ∀ l, ((∃ t : Pow K l, Net (r n : R) t) ∧ ∀ m, (∃ t : Pow K m, Net (r n : R) t) → l ≤ m) → l = k := by
    intro n
    obtain ⟨L, _, hL⟩ := compact_net hK (r_pos (R := R) n)
    obtain ⟨t, ht⟩ := exists_tuple L
    obtain ⟨k, h1, h2⟩ := exists_least (fun k => ∃ t : Pow K k, Net (r n : R) t) ⟨_, t, fun x => by
      obtain ⟨y, hy, hd⟩ := hL x trivial
      obtain ⟨i, hi⟩ := ht y hy
      exact ⟨i, y, hi, le_of_lt' hd⟩⟩
    exact ⟨k, ⟨h1, h2⟩, fun l hl => Nat.le_antisymm (hl.2 k h1) (h2 l hl.1)⟩
  obtain ⟨g⟩ := hC (fun n => {t : Pow K (the _ (hk n)).1 // Net (r n : R) t})
    (fun n => compact_subtype (compact_of_closed (pow_compact hK _) (net_closed _ _)))
    fun n => (the _ (hk n)).2.1.elim fun t ht => ⟨⟨t, ht⟩⟩
  let S : K → Prop := fun y => ∃ n i, At (g n).1 i y
  let code : K → Nat → Prop := fun y c => ∃ n i, c = pair n i ∧ At (g n).1 i y
  have hf : ∀ y, ∃ c, ((S y → code y c ∧ ∀ d, code y d → c ≤ d) ∧ (¬ S y → c = 0)) ∧
      ∀ c', ((S y → code y c' ∧ ∀ d, code y d → c' ≤ d) ∧ (¬ S y → c' = 0)) → c' = c := by
    intro y
    rcases em (S y) with h | h
    · obtain ⟨n, i, hi⟩ := id h
      obtain ⟨c, h1, h2⟩ := exists_least (code y) ⟨_, n, i, rfl, hi⟩
      exact ⟨c, ⟨fun _ => ⟨h1, h2⟩, fun h' => (h' h).elim⟩, fun c' hc' =>
        Nat.le_antisymm ((hc'.1 h).2 c h1) (h2 c' (hc'.1 h).1)⟩
    · exact ⟨0, ⟨fun h' => (h h').elim, fun _ => rfl⟩, fun c' hc' => hc'.2 h⟩
  refine ⟨S, ⟨fun y => (the _ (hf y)).1, fun x y hx hy he => ?_⟩, fun x ε hε => ?_⟩
  · obtain ⟨n, i, e1, h1⟩ := ((the _ (hf x)).2.1 hx).1
    obtain ⟨m, j, e2, h2⟩ := ((the _ (hf y)).2.1 hy).1
    obtain ⟨rfl, rfl⟩ := pair_inj (e1.symm.trans (he.trans e2))
    exact At_unique _ _ _ _ h1 h2
  · obtain ⟨N, hN⟩ := exists_r_lt hε
    obtain ⟨i, y, hy, hd⟩ := (g N).2 x
    exact ⟨y, ⟨N, i, hy⟩, lt_of_le_of_lt' hd (hN N (Nat.le_refl _))⟩

end MazurZF
