import MazurZF.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# Classical logic without choice, and arithmetic in a complete ordered field

Mathlib is imported only for the tactics `ring`, `module` and `abel`; the order tactics of Mathlib use
`Classical.choice`, so order arguments are done with the small tactics `lin` and `slin` below.
-/

namespace MazurZF

universe u

/-- Excluded middle, as a hypothesis. -/
class EM : Prop where
  em : ∀ p : Prop, p ∨ ¬ p

/-- Definite description (unique choice), as a hypothesis. -/
class UC : Type (u + 1) where
  the : ∀ α : Type u, (∃ a : α, ∀ b : α, b = a) → α

theorem em [EM] (p : Prop) : p ∨ ¬ p := EM.em p

theorem by_contra [EM] {p : Prop} (h : ¬ p → False) : p := (em p).elim id fun hp => (h hp).elim

theorem not_forall [EM] {α : Sort*} {p : α → Prop} (h : ¬ ∀ x, p x) : ∃ x, ¬ p x :=
  by_contra fun h2 => h fun x => by_contra fun hx => h2 ⟨x, hx⟩

/-- The unique element of a type in which `p` holds. -/
def the [UC.{u}] {α : Type u} (p : α → Prop) (h : ∃ a, p a ∧ ∀ b, p b → b = a) : {a // p a} :=
  UC.the {a // p a} (h.elim fun a ha => ⟨⟨a, ha.1⟩, fun b => Subtype.ext (ha.2 b.1 b.2)⟩)

/-- Unique choice in small types follows from unique choice in larger ones. -/
@[reducible] def UC.down (h : UC.{u}) : UC.{0} :=
  ⟨fun α e => (h.the (ULift.{u} α) (e.elim fun a ha => ⟨⟨a⟩, fun b => congrArg ULift.up (ha b.down)⟩)).down⟩

/-- Every proposition is decidable. -/
def dec [EM] [UC.{0}] (p : Prop) : Decidable p :=
  UC.the (Decidable p) ((em p).elim (fun h => ⟨.isTrue h, fun _ => Subsingleton.elim _ _⟩)
    fun h => ⟨.isFalse h, fun _ => Subsingleton.elim _ _⟩)

theorem exists_least [EM] (p : Nat → Prop) (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  apply by_contra
  intro hc
  have key : ∀ N m, m < N → ¬ p m := by
    intro N
    induction N with
    | zero => exact fun m hm => (Nat.not_lt_zero m hm).elim
    | succ N ih =>
      intro m hm hp
      exact hc ⟨m, hp, fun k hk => (Nat.lt_or_ge k m).elim
        (fun h => (ih k (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hm)) hk).elim) id⟩
  obtain ⟨n, hn⟩ := h
  exact key (n + 1) n (Nat.lt_succ_self n) hn

section Field

variable {R : Type} [RealField R]

instance commRing : CommRing R where
  add_assoc := RealField.add_assoc
  zero_add := RealField.zero_add
  add_zero a := (RealField.add_comm a 0).trans (RealField.zero_add a)
  add_comm := RealField.add_comm
  neg_add_cancel := RealField.neg_add_cancel
  mul_assoc := RealField.mul_assoc
  mul_comm := RealField.mul_comm
  one_mul := RealField.one_mul
  mul_one a := (RealField.mul_comm a 1).trans (RealField.one_mul a)
  left_distrib := RealField.mul_add
  right_distrib a b c := by
    rw [RealField.mul_comm, RealField.mul_add, RealField.mul_comm c, RealField.mul_comm c]
  zero_mul a := by
    have h : (0 : R) * a + 0 * a = 0 * a := by
      rw [RealField.mul_comm, ← RealField.mul_add, RealField.zero_add]
    have h2 := congrArg (fun t => -(0 * a) + t) h
    simp only [← RealField.add_assoc, RealField.neg_add_cancel, RealField.zero_add] at h2
    exact h2
  mul_zero a := by
    have h : a * (0 : R) + a * 0 = a * 0 := by rw [← RealField.mul_add, RealField.zero_add]
    have h2 := congrArg (fun t => -(a * 0) + t) h
    simp only [← RealField.add_assoc, RealField.neg_add_cancel, RealField.zero_add] at h2
    exact h2
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem le_rfl' (a : R) : a ≤ a := RealField.le_refl a
theorem le_tr {a b c : R} (h : a ≤ b) (h' : b ≤ c) : a ≤ c := RealField.le_trans a b c h h'
theorem lt_iff {a b : R} : a < b ↔ ¬ b ≤ a := Iff.rfl
theorem le_of_lt' {a b : R} (h : a < b) : a ≤ b := (RealField.le_total a b).resolve_right h
theorem le_of_not_lt [EM] {a b : R} (h : ¬ a < b) : b ≤ a := by_contra h
theorem lt_or_le [EM] (a b : R) : a < b ∨ b ≤ a := (em (b ≤ a)).symm

theorem nn_of_le {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have := RealField.add_le_add_left a b (-a) h
  rwa [show -a + a = 0 by ring, show -a + b = b - a by ring] at this
theorem le_of_nn {a b s : R} (h : 0 ≤ s) (e : b - a = s) : a ≤ b := by
  have := RealField.add_le_add_left 0 s a h
  rwa [show a + 0 = a by ring, ← e, show a + (b - a) = b by ring] at this
theorem nn_add {a b : R} (h : 0 ≤ a) (h' : 0 ≤ b) : 0 ≤ a + b := by
  have := RealField.add_le_add_left 0 b a h'
  rw [show a + 0 = a by ring] at this
  exact le_tr h this
theorem pos_add {a b : R} (h : 0 < a) (h' : 0 ≤ b) : 0 < a + b := fun h2 =>
  h (le_of_nn (nn_add (nn_of_le h2) h') (by ring))
theorem pos_of_lt {a b : R} (h : a < b) : 0 < b - a := fun h2 => h (le_of_nn (nn_of_le h2) (by ring))
theorem lt_of_pos {a b s : R} (h : 0 < s) (e : b - a = s) : a < b := fun h2 =>
  h (by rw [← e]; exact le_of_nn (nn_of_le h2) (by ring))
theorem nn_mul {a b : R} (h : 0 ≤ a) (h' : 0 ≤ b) : 0 ≤ a * b := RealField.mul_nonneg a b h h'

/-- `lin [h₁, …, hₙ]` proves `a ≤ b` if `b - a` is the sum of the differences of the `hᵢ : aᵢ ≤ bᵢ`. -/
syntax "nnsum" "[" term,* "]" : term
macro_rules
  | `(nnsum []) => `(le_rfl' 0)
  | `(nnsum [$h]) => `(nn_add (nn_of_le $h) (le_rfl' 0))
  | `(nnsum [$h, $hs,*]) => `(nn_add (nn_of_le $h) (nnsum [$hs,*]))
macro "lin" "[" hs:term,* "]" : tactic => `(tactic| exact le_of_nn (nnsum [$hs,*]) (by ring))
/-- The same for `a < b`, where `h₀` is a strict inequality. -/
macro "slin" h:term:max "[" hs:term,* "]" : tactic =>
  `(tactic| exact lt_of_pos (pos_add (pos_of_lt $h) (nnsum [$hs,*])) (by ring))

theorem lt_of_le_of_lt' {a b c : R} (h : a ≤ b) (h' : b < c) : a < c := by slin h' [h]
theorem lt_of_lt_of_le' {a b c : R} (h : a < b) (h' : b ≤ c) : a < c := by slin h [h']

theorem mul_le {a b c : R} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  le_of_nn (nn_mul hc (nn_of_le h)) (by ring)

theorem sq_nn (a : R) : 0 ≤ a * a := by
  rcases RealField.le_total 0 a with h | h
  · exact nn_mul h h
  · have := nn_mul (nn_of_le h) (nn_of_le h)
    rwa [show (0 - a) * (0 - a) = a * a by ring] at this

theorem zero_lt_one' : (0 : R) < 1 := fun h => by
  have h1 := sq_nn (1 : R)
  rw [show (1 : R) * 1 = 1 by ring] at h1
  exact RealField.zero_ne_one (RealField.le_antisymm _ _ h1 h)
theorem zero_le_one' : (0 : R) ≤ 1 := le_of_lt' zero_lt_one'

theorem ne_of_pos {a : R} (h : 0 < a) : a ≠ 0 := fun e => h (e ▸ le_rfl' _)

theorem exists_inv_pos {a : R} (h : 0 < a) : ∃ b, a * b = 1 ∧ 0 < b := by
  obtain ⟨b, hb⟩ := RealField.exists_inv a (ne_of_pos h)
  refine ⟨b, hb, fun hb0 => zero_lt_one' (R := R) ?_⟩
  have := nn_mul (le_of_lt' h) (nn_of_le hb0)
  rw [show a * (0 - b) = - (a * b) by ring, hb] at this
  lin [this]

theorem mul_pos' {a b : R} (h : 0 < a) (h' : 0 < b) : 0 < a * b := fun h2 => by
  obtain ⟨c, hc, hc0⟩ := exists_inv_pos h
  have := nn_mul (le_of_lt' hc0) (nn_of_le h2)
  rw [show c * (0 - a * b) = - ((a * c) * b) by ring, hc] at this
  exact h' (by lin [this])

theorem exists_half : ∃ h : R, h + h = 1 ∧ 0 < h := by
  have h2 : (0 : R) < 1 + 1 := pos_add zero_lt_one' zero_le_one'
  obtain ⟨b, hb, hb0⟩ := exists_inv_pos h2
  exact ⟨b, by rw [← hb]; ring, hb0⟩

/-- Every positive number is the sum of two equal positive numbers. -/
theorem halve {ε : R} (h : 0 < ε) : ∃ δ, 0 < δ ∧ ε = δ + δ := by
  obtain ⟨b, hb, hb0⟩ := exists_half (R := R)
  exact ⟨b * ε, mul_pos' hb0 h, by rw [show b * ε + b * ε = (b + b) * ε by ring, hb]; ring⟩

/-- A positive `δ` with `δ * M ≤ ε`. -/
theorem exists_small [EM] {ε : R} (h : 0 < ε) (M : R) : ∃ δ, 0 < δ ∧ δ * M ≤ ε := by
  rcases lt_or_le 0 M with hM | hM
  · obtain ⟨b, hb, hb0⟩ := exists_inv_pos hM
    exact ⟨b * ε, mul_pos' hb0 h, by
      rw [show b * ε * M = (M * b) * ε by ring, hb]; lin []⟩
  · exact ⟨1, zero_lt_one', by lin [hM, le_of_lt' h]⟩

theorem exists_min [EM] {a b : R} (ha : 0 < a) (hb : 0 < b) : ∃ c, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  rcases RealField.le_total a b with h | h
  · exact ⟨a, ha, le_rfl' _, h⟩
  · exact ⟨b, hb, h, le_rfl' _⟩

/-! ### Powers of one half -/

variable [UC.{0}]

def half : R := (the (fun h : R => h + h = 1) (by
  obtain ⟨h, hh, h0⟩ := exists_half (R := R)
  refine ⟨h, hh, fun b hb => ?_⟩
  calc b = (h + h) * b := by rw [hh]; ring
    _ = h * (b + b) := by ring
    _ = h := by rw [hb]; ring)).1

theorem half_add : (half : R) + half = 1 := (the (fun h : R => h + h = 1) _).2
theorem half_pos : (0 : R) < half := fun h => by
  have := nn_add (nn_of_le h) (nn_of_le h)
  rw [show (0 : R) - half + (0 - half) = - (half + half) by ring, half_add] at this
  exact zero_lt_one' (R := R) (by lin [this])

/-- `r n = 2⁻ⁿ`. -/
def r : Nat → R
  | 0 => 1
  | n + 1 => half * r n

theorem r_pos : ∀ n, (0 : R) < r n
  | 0 => zero_lt_one'
  | n + 1 => mul_pos' half_pos (r_pos n)

theorem r_nn (n : Nat) : (0 : R) ≤ r n := le_of_lt' (r_pos n)

theorem r_succ (n : Nat) : (r (n + 1) : R) + r (n + 1) = r n := by
  show half * r n + half * r n = _
  rw [show (half : R) * r n + half * r n = (half + half) * r n by ring, half_add]; ring

theorem r_anti {m n : Nat} (h : m ≤ n) : (r n : R) ≤ r m := by
  induction h with
  | refl => exact le_rfl' _
  | @step k _ ih =>
    refine le_tr ?_ ih
    rw [← r_succ k]
    lin [r_nn (R := R) (k + 1)]

theorem r_le_one (n : Nat) : (r n : R) ≤ 1 := r_anti (Nat.zero_le n)

theorem exists_r_lt [EM] {ε : R} (h : 0 < ε) : ∃ N, ∀ n, N ≤ n → (r n : R) < ε := by
  apply by_contra
  intro hc
  have hb : ∀ n, ε ≤ (r n : R) := fun n => by_contra fun hn =>
    hc ⟨n, fun m hm => lt_of_le_of_lt' (r_anti hm) hn⟩
  obtain ⟨s, hs, hs'⟩ := RealField.exists_lub (fun x : R => ∀ n, x ≤ r n) ⟨ε, hb⟩ ⟨r 0, fun x hx => hx 0⟩
  have h2 : s + s ≤ s := hs _ fun n => by
    rw [← r_succ n]
    lin [hs' (r (n + 1)) fun x hx => hx _, hs' (r (n + 1)) fun x hx => hx _]
  exact h (by lin [h2, hs ε hb])

/-! ### Suprema, absolute values, limits -/

theorem exists_unique_lub (S : R → Prop) (h : ∃ x, S x) (b : ∃ b, ∀ x, S x → x ≤ b) :
    ∃ s, ((∀ x, S x → x ≤ s) ∧ ∀ b, (∀ x, S x → x ≤ b) → s ≤ b) ∧
      ∀ t, ((∀ x, S x → x ≤ t) ∧ ∀ b, (∀ x, S x → x ≤ b) → t ≤ b) → t = s := by
  obtain ⟨s, h1, h2⟩ := RealField.exists_lub S h b
  exact ⟨s, ⟨h1, h2⟩, fun t ht => RealField.le_antisymm _ _ (ht.2 _ h1) (h2 _ ht.1)⟩

def sup (S : R → Prop) (h : ∃ x, S x) (b : ∃ b, ∀ x, S x → x ≤ b) : R :=
  (the _ (exists_unique_lub S h b)).1
theorem le_sup {S : R → Prop} {h b} {x : R} (hx : S x) : x ≤ sup S h b :=
  (the _ (exists_unique_lub S h b)).2.1 x hx
theorem sup_le {S : R → Prop} {h b} {c : R} (hc : ∀ x, S x → x ≤ c) : sup S h b ≤ c :=
  (the _ (exists_unique_lub S h b)).2.2 c hc

variable [EM]

def max' (a b : R) : R := @ite _ (a ≤ b) (dec _) b a
theorem max'_cases (a b : R) : (a ≤ b ∧ max' a b = b) ∨ (b ≤ a ∧ max' a b = a) := by
  rcases em (a ≤ b) with h | h
  · exact .inl ⟨h, @ite_eq_left _ (dec _) h _ _ _⟩
  · exact .inr ⟨le_of_lt' h, @ite_eq_right _ (dec _) h _ _ _⟩

def abs (a : R) : R := max' a (-a)
theorem le_abs (a : R) : a ≤ abs a := by
  rcases max'_cases a (-a) with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [abs, e]
  · exact h
  · exact le_rfl' _
theorem neg_le_abs (a : R) : -a ≤ abs a := by
  rcases max'_cases a (-a) with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [abs, e]
  · exact le_rfl' _
  · exact h
theorem abs_le {a b : R} (h : a ≤ b) (h' : -a ≤ b) : abs a ≤ b := by
  rcases max'_cases a (-a) with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [abs, e] <;> assumption
theorem abs_nn (a : R) : 0 ≤ abs a := by
  rcases RealField.le_total 0 a with h | h
  · exact le_tr h (le_abs a)
  · exact le_tr (by lin [h]) (neg_le_abs a)
theorem abs_neg (a : R) : abs (-a) = abs a :=
  RealField.le_antisymm _ _ (abs_le (neg_le_abs a) (by rw [neg_neg]; exact le_abs a))
    (abs_le (by have := neg_le_abs (-a); rwa [neg_neg] at this) (le_abs _))
theorem abs_add (a b : R) : abs (a + b) ≤ abs a + abs b :=
  abs_le (by lin [le_abs a, le_abs b]) (by lin [neg_le_abs a, neg_le_abs b])
theorem abs_of_nn {a : R} (h : 0 ≤ a) : abs a = a :=
  RealField.le_antisymm _ _ (abs_le (le_rfl' _) (by lin [h, h])) (le_abs a)
theorem abs_mul {a : R} (h : 0 ≤ a) (b : R) : abs (a * b) = a * abs b := by
  apply RealField.le_antisymm
  · exact abs_le (mul_le h (le_abs b)) (by
      have := mul_le h (neg_le_abs b)
      rwa [show a * -b = -(a * b) by ring] at this)
  · rcases max'_cases b (-b) with ⟨_, e⟩ | ⟨_, e⟩
    · rw [abs, abs, e, show a * -b = -(a * b) by ring]; exact neg_le_abs _
    · rw [show abs b = b from e]; exact le_abs _
theorem eq_zero_of_abs {a : R} (h : abs a ≤ 0) : a = 0 :=
  RealField.le_antisymm _ _ (le_tr (le_abs a) h) (by lin [neg_le_abs a, h])

/-- The minimum of `a` and `1`. -/
def cut (a : R) : R := @ite _ (a ≤ 1) (dec _) a 1
theorem cut_cases (a : R) : (a ≤ 1 ∧ cut a = a) ∨ (1 ≤ a ∧ cut a = 1) := by
  rcases em (a ≤ 1) with h | h
  · exact .inl ⟨h, @ite_eq_left _ (dec _) h _ _ _⟩
  · exact .inr ⟨le_of_lt' h, @ite_eq_right _ (dec _) h _ _ _⟩
theorem cut_le_one (a : R) : cut a ≤ 1 := by
  rcases cut_cases a with ⟨h, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact h
  · exact le_rfl' _
theorem cut_nn {a : R} (h : 0 ≤ a) : 0 ≤ cut a := by
  rcases cut_cases a with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact h
  · exact zero_le_one'
theorem cut_eq_zero {a : R} (h : cut a = 0) : a = 0 := by
  rcases cut_cases a with ⟨_, e⟩ | ⟨_, e⟩
  · rw [← e, h]
  · exact (RealField.zero_ne_one (h.symm.trans e)).elim
theorem cut_zero : cut (0 : R) = 0 := by
  rcases cut_cases (0 : R) with ⟨_, e⟩ | ⟨h, _⟩
  · exact e
  · exact (zero_lt_one' h).elim
theorem cut_lip {a b d : R} (hd : 0 ≤ d) (h : a ≤ b + d) : cut a ≤ cut b + d := by
  rcases cut_cases b with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · refine le_tr ?_ h
    rcases cut_cases a with ⟨_, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact le_rfl' _
    · exact h
  · lin [cut_le_one a, hd]

/-- Cauchy sequences in `R` converge. -/
theorem exists_limit (s : Nat → R) (h : ∀ ε : R, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → s m - s n ≤ ε) :
    ∃ x, ∀ ε : R, 0 < ε → ∃ N, ∀ n, N ≤ n → abs (s n - x) ≤ ε := by
  obtain ⟨N₀, h₀⟩ := h 1 zero_lt_one'
  obtain ⟨x, hx, hx'⟩ := RealField.exists_lub (fun x => ∃ N, ∀ n, N ≤ n → x ≤ s n)
    ⟨s N₀ - 1, N₀, fun n hn => by lin [h₀ N₀ n (Nat.le_refl _) hn]⟩
    ⟨s N₀ + 1, fun y ⟨N, hN⟩ => by
      lin [hN _ (Nat.le_max_left N N₀), h₀ _ N₀ (Nat.le_max_right N N₀) (Nat.le_refl _)]⟩
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => abs_le ?_ ?_⟩
  · lin [hx (s n - ε) ⟨N, fun m hm => by lin [hN n m hn hm]⟩]
  · lin [hx' (s n + ε) fun y ⟨M, hM⟩ => by
      lin [hM _ (Nat.le_max_left M N), hN _ n (Nat.le_max_right M N) hn]]

theorem le_of_forall_pos {a b : R} (h : ∀ ε : R, 0 < ε → a ≤ b + ε) : a ≤ b := by_contra fun hab => by
  obtain ⟨δ, hδ, e⟩ := halve (pos_of_lt (show b < a from hab))
  exact hδ (le_of_nn (nn_of_le (h δ hδ)) (by
    rw [show (b + δ - a : R) = δ - (a - b) by ring, e]; ring))

end Field

end MazurZF
