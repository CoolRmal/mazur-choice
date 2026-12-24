import MazurZF.MazurToChoice
import MazurZF.ChoiceToSeparable

/-!
# Separability of compact metric spaces gives Mazur's theorem

The closed convex hull is complete and totally bounded, and the iterated midpoints of a countable dense
subset of the compact set are dense in it.  Least codes replace choices in the usual compactness proof.
-/

namespace MazurZF

universe u

open MetricSpace

variable {R : Type} [RealField R]

theorem list_prod {α β γ : Type*} (f : α → β → γ) (L : List α) (M : List β) :
    ∃ P : List γ, ∀ a, a ∈ L → ∀ b, b ∈ M → f a b ∈ P := by
  induction L with
  | nil => exact ⟨[], fun a h => (List.not_mem_nil h).elim⟩
  | cons a L ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨M.map (f a) ++ P, fun a' ha' b hb => ?_⟩
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact List.mem_append.2 (.inl (List.mem_map.2 ⟨b, hb, rfl⟩))
    · exact List.mem_append.2 (.inr (hP a' ha' b hb))

section Grid

variable [UC.{0}]

theorem half_mul_add (t : R) : half * t + half * t = t := by
  calc half * t + half * t = (half + half) * t := by ring
    _ = t := by rw [half_add]; ring

theorem half_nn : (0 : R) ≤ half := le_of_lt' half_pos

variable [EM]

theorem half_abs {t s : R} {n : Nat} (h : abs (t - s) ≤ r n) : abs (half * (t - s)) ≤ r (n + 1) := by
  rw [abs_mul half_nn]; exact mul_le half_nn h

/-- Numbers in `[0,1]` are approximated by any set that contains `0` and `1` and is closed under midpoints. -/
theorem dyadic (Q : R → Prop) (h0 : Q 0) (h1 : Q 1) (hm : ∀ a b, Q a → Q b → Q (half * a + half * b)) (n : Nat) :
    ∀ t : R, 0 ≤ t → t ≤ 1 → ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ abs (t - s) ≤ r n ∧ Q s := by
  induction n with
  | zero => exact fun t ht ht' => ⟨0, le_rfl' _, zero_le_one', abs_le (show t - 0 ≤ 1 by lin [ht'])
      (show -(t - 0) ≤ 1 by lin [ht, zero_le_one' (R := R)]), h0⟩
  | succ n ih =>
    intro t ht ht'
    have hh := half_add (R := R)
    rcases RealField.le_total t half with h | h
    · obtain ⟨s, s0, s1, hd, hs⟩ := ih (t + t) (nn_add ht ht) (by rw [← hh]; lin [h, h])
      refine ⟨half * s + half * 0, by have := nn_mul half_nn s0; lin [this], ?_, ?_, hm _ _ hs h0⟩
      · have := mul_le half_nn s1
        have h2 : (half : R) ≤ 1 := by rw [← hh]; lin [half_nn (R := R)]
        lin [this, h2]
      · have := half_abs hd
        rwa [show half * (t + t - s) = (half * t + half * t) - (half * s + half * 0) by ring,
          half_mul_add] at this
    · obtain ⟨s, s0, s1, hd, hs⟩ := ih (t + t - 1) (by rw [← hh]; lin [h, h]) (by lin [ht', ht'])
      refine ⟨half * s + half * 1, nn_add (nn_mul half_nn s0) (by
        rw [show (half : R) * 1 = half by ring]; exact half_nn), ?_, ?_, hm _ _ hs h1⟩
      · have := mul_le half_nn s1
        rw [show (half : R) * 1 = half by ring] at this ⊢
        rw [← hh]; lin [this]
      · have := half_abs hd
        rwa [show half * (t + t - 1 - s) = (half * t + half * t) - (half * s + half * 1) by ring,
          half_mul_add] at this

/-- `[0,1]` is totally bounded. -/
theorem grid (n : Nat) : ∃ L : List R, ∀ t : R, 0 ≤ t → t ≤ 1 →
    ∃ s, s ∈ L ∧ 0 ≤ s ∧ s ≤ 1 ∧ abs (t - s) ≤ r n := by
  have key : ∀ n, ∃ L : List R, ∀ t : R, 0 ≤ t → t ≤ 1 → ∃ s, s ∈ L ∧ abs (t - s) ≤ r n := by
    intro n
    induction n with
    | zero => exact ⟨[0], fun t ht ht' => ⟨0, List.mem_singleton.2 rfl, abs_le (show t - 0 ≤ 1 by lin [ht'])
        (show -(t - 0) ≤ 1 by lin [ht, zero_le_one' (R := R)])⟩⟩
    | succ n ih =>
      obtain ⟨L, hL⟩ := ih
      obtain ⟨P, hP⟩ := list_prod (fun a b : R => half * a + b) L [0, half]
      have hh := half_add (R := R)
      refine ⟨P, fun t ht ht' => ?_⟩
      rcases RealField.le_total t half with h | h
      · obtain ⟨s, hs, hd⟩ := hL (t + t) (nn_add ht ht) (by rw [← hh]; lin [h, h])
        refine ⟨_, hP s hs 0 List.mem_cons_self, ?_⟩
        have := half_abs hd
        rwa [show half * (t + t - s) = (half * t + half * t) - (half * s + 0) by ring, half_mul_add] at this
      · obtain ⟨s, hs, hd⟩ := hL (t + t - 1) (by rw [← hh]; lin [h, h]) (by lin [ht', ht'])
        refine ⟨_, hP s hs half (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
        have := half_abs hd
        rwa [show half * (t + t - 1 - s) = (half * t + half * t) - (half * s + half) by ring,
          half_mul_add] at this
  -- keep one point of `[0,1]` near each grid point
  obtain ⟨L, hL⟩ := key (n + 1)
  obtain ⟨L', hL'⟩ := list_filter (fun s : R => ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ abs (t - s) ≤ r (n + 1)) L
  obtain ⟨M, _, h2⟩ := list_choice (fun s t : R => 0 ≤ t ∧ t ≤ 1 ∧ abs (t - s) ≤ r (n + 1)) L'
    fun s hs => ((hL' s).1 hs).2
  refine ⟨M, fun t ht ht' => ?_⟩
  obtain ⟨s, hs, hd⟩ := hL t ht ht'
  obtain ⟨t', ht'M, a0, a1, hd'⟩ := h2 s ((hL' s).2 ⟨hs, t, ht, ht', hd⟩)
  refine ⟨t', ht'M, a0, a1, ?_⟩
  have h3 := abs_add (t - s) (-(t' - s))
  rw [abs_neg, show t - s + -(t' - s) = t - t' by ring] at h3
  rw [← r_succ n]
  lin [h3, hd, hd']

end Grid

section Banach

variable {E : Type u} [BanachSpace R E]

variable (R E) in
@[reducible] def addCommGroup : AddCommGroup E where
  add_assoc := BanachSpace.add_assoc (R := R)
  zero_add := BanachSpace.zero_add (R := R)
  add_zero a := (BanachSpace.add_comm (R := R) a 0).trans (BanachSpace.zero_add (R := R) a)
  add_comm := BanachSpace.add_comm (R := R)
  neg_add_cancel := BanachSpace.neg_add_cancel (R := R)
  nsmul := nsmulRec
  zsmul := zsmulRec

variable (R E) in
@[reducible] def module : @Module R E _ (addCommGroup R E).toAddCommMonoid :=
  letI := addCommGroup R E
  { one_smul := BanachSpace.one_smul
    mul_smul := BanachSpace.mul_smul
    smul_add := BanachSpace.smul_add
    add_smul := BanachSpace.add_smul
    smul_zero := fun a => by
      have h : a • (0 : E) + a • (0 : E) = a • (0 : E) + 0 := by
        rw [← BanachSpace.smul_add, BanachSpace.zero_add (R := R), add_zero]
      exact add_left_cancel h
    zero_smul := fun x => by
      have h : (0 : R) • x + (0 : R) • x = (0 : R) • x + 0 := by
        rw [← BanachSpace.add_smul, RealField.zero_add, add_zero]
      exact add_left_cancel h }

/-- Linear identities in a Banach space over `R`. -/
macro "vec" R:term:max E:term:max : tactic =>
  `(tactic| (letI := addCommGroup $R $E; letI := MazurZF.module $R $E; module))

theorem norm_nn (x : E) : (0 : R) ≤ BanachSpace.norm x := by
  have h := dist_nn (R := R) x 0
  rwa [show (dist x 0 : R) = BanachSpace.norm (x + -(0 : E)) from rfl, show x + -(0 : E) = x by vec R E] at h

theorem norm_smul_le [EM] [UC.{0}] (a : R) (x : E) :
    BanachSpace.norm (a • x) ≤ abs a * BanachSpace.norm x := by
  rcases RealField.le_total 0 a with h | h
  · rw [BanachSpace.norm_smul a x h, abs_of_nn h]; exact le_rfl' _
  · have h' : 0 ≤ -a := by lin [h]
    rw [← BanachSpace.norm_neg, show -(a • x) = (-a) • x by vec R E, BanachSpace.norm_smul _ x h',
      ← abs_neg a, abs_of_nn h']
    exact le_rfl' _

theorem dist_combo {t : R} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x y x' y' : E) {c : R}
    (hx : dist x x' ≤ c) (hy : dist y y' ≤ c) :
    dist (t • x + (1 + -t) • y) (t • x' + (1 + -t) • y') ≤ c := by
  have h1' : 0 ≤ 1 + -t := by lin [h1]
  have h := BanachSpace.norm_add_le (R := R) (t • (x + -x')) ((1 + -t) • (y + -y'))
  rw [BanachSpace.norm_smul _ _ h0, BanachSpace.norm_smul _ _ h1',
    show t • (x + -x') + (1 + -t) • (y + -y')
      = (t • x + (1 + -t) • y) + -(t • x' + (1 + -t) • y') by vec R E] at h
  have a := mul_le h0 hx
  have b := mul_le h1' hy
  refine le_tr h (le_tr (b := t * c + (1 + -t) * c) ?_ (by lin []))
  exact le_of_nn (nn_add (nn_of_le a) (nn_of_le b)) (by
    show _ - (t * dist x x' + (1 + -t) * dist y y') = _
    ring)

/-- The distance of two points on a segment. -/
theorem dist_segment [EM] [UC.{0}] (t s : R) (x y : E) :
    dist (t • x + (1 + -t) • y) (s • x + (1 + -s) • y) ≤ abs (t - s) * (dist x y : R) := by
  have h := norm_smul_le (t - s) (x + -y)
  rwa [show (t - s) • (x + -y) = (t • x + (1 + -t) • y) + -(s • x + (1 + -s) • y) by vec R E] at h

/-! ### The hull of a compact set is totally bounded -/

variable (R) in
def TB (A : E → Prop) : Prop :=
  ∀ ε : R, 0 < ε → ∃ L : List E, ∀ x, A x → ∃ y, y ∈ L ∧ dist x y ≤ ε

variable (R) in
/-- The convex hull of `0` and the points of the list. -/
def J : List E → E → Prop
  | [], z => z = 0
  | x :: L, z => ∃ t : R, 0 ≤ t ∧ t ≤ 1 ∧ ∃ a, J L a ∧ z = t • x + (1 + -t) • a

theorem J_nonempty (L : List E) : ∃ a, J R L a := by
  induction L with
  | nil => exact ⟨0, rfl⟩
  | cons x L ih => exact ih.elim fun a ha => ⟨_, 0, le_rfl' _, zero_le_one', a, ha, rfl⟩

theorem mem_J (L : List E) : ∀ x, x ∈ L → J R L x := by
  induction L with
  | nil => exact fun x h => (List.not_mem_nil h).elim
  | cons y L ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨a, ha⟩ := J_nonempty (R := R) L
      exact ⟨1, zero_le_one', le_rfl' _, a, ha, by vec R E⟩
    · exact ⟨0, le_rfl' _, zero_le_one', x, ih x hx, by vec R E⟩

theorem J_convex [EM] (L : List E) : IsConvex R (J R L) := by
  induction L with
  | nil =>
    rintro x y rfl rfl t _ _
    show t • (0 : E) + (1 + -t) • (0 : E) = 0
    vec R E
  | cons x L ih =>
    rintro _ _ ⟨t₁, a0, a1, a, ha, rfl⟩ ⟨t₂, b0, b1, b, hb, rfl⟩ s s0 s1
    have s1' : 0 ≤ 1 + -s := by lin [s1]
    have p : 0 ≤ s * (1 + -t₁) := nn_mul s0 (by lin [a1])
    have q : 0 ≤ (1 + -s) * (1 + -t₂) := nn_mul s1' (by lin [b1])
    have hT : 0 ≤ s * t₁ + (1 + -s) * t₂ := nn_add (nn_mul s0 a0) (nn_mul s1' b0)
    have hT' : s * t₁ + (1 + -s) * t₂ ≤ 1 := le_of_nn (nn_add p q) (by ring)
    rcases em (s * (1 + -t₁) + (1 + -s) * (1 + -t₂) ≤ 0) with h | h
    · have p0 : s * (1 + -t₁) = 0 := RealField.le_antisymm _ _ (by lin [h, q]) p
      have q0 : (1 + -s) * (1 + -t₂) = 0 := RealField.le_antisymm _ _ (by lin [h, p]) q
      refine ⟨1, zero_le_one', le_rfl' _, a, ha, ?_⟩
      have e : s * t₁ + (1 + -s) * t₂ = 1 := by
        calc _ = 1 - s * (1 + -t₁) - (1 + -s) * (1 + -t₂) := by ring
          _ = 1 := by rw [p0, q0]; ring
      calc _ = (s * t₁ + (1 + -s) * t₂) • x + ((s * (1 + -t₁)) • a + ((1 + -s) * (1 + -t₂)) • b) := by
            vec R E
        _ = _ := by rw [e, p0, q0]; vec R E
    · obtain ⟨v, hv, hv0⟩ := exists_inv_pos (show 0 < s * (1 + -t₁) + (1 + -s) * (1 + -t₂) from h)
      have hv0 := le_of_lt' hv0
      have e1 : 1 + -(v * (s * (1 + -t₁))) = v * ((1 + -s) * (1 + -t₂)) := by
        calc _ = (s * (1 + -t₁) + (1 + -s) * (1 + -t₂)) * v + -(v * (s * (1 + -t₁))) := by rw [hv]
          _ = _ := by ring
      refine ⟨s * t₁ + (1 + -s) * t₂, hT, hT', _,
        ih a b ha hb (v * (s * (1 + -t₁))) (nn_mul hv0 p)
          (le_of_nn (nn_mul hv0 q) (by rw [← e1]; ring)), ?_⟩
      rw [e1]
      calc _ = (s * t₁ + (1 + -s) * t₂) • x
            + ((1 : R) • (s * (1 + -t₁)) • a + (1 : R) • ((1 + -s) * (1 + -t₂)) • b) := by vec R E
        _ = (s * t₁ + (1 + -s) * t₂) • x
            + (((s * (1 + -t₁) + (1 + -s) * (1 + -t₂)) * v) • (s * (1 + -t₁)) • a
              + ((s * (1 + -t₁) + (1 + -s) * (1 + -t₂)) * v) • ((1 + -s) * (1 + -t₂)) • b) := by rw [hv]
        _ = _ := by vec R E

theorem TB_bounded [EM] {A : E → Prop} (h : TB R A) : ∃ M : R, ∀ x, A x → BanachSpace.norm x ≤ M := by
  obtain ⟨L, hL⟩ := h 1 zero_lt_one'
  have key : ∀ L : List E, ∃ M : R, ∀ y, y ∈ L → BanachSpace.norm y ≤ M := by
    intro L
    induction L with
    | nil => exact ⟨0, fun y h => (List.not_mem_nil h).elim⟩
    | cons a L ih =>
      obtain ⟨M, hM⟩ := ih
      rcases RealField.le_total M (BanachSpace.norm a) with h | h
      · refine ⟨BanachSpace.norm a, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_rfl' _
        · exact le_tr (hM y hy) h
      · refine ⟨M, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h
        · exact hM y hy
  obtain ⟨M, hM⟩ := key L
  refine ⟨1 + M, fun x hx => ?_⟩
  obtain ⟨y, hy, hd⟩ := hL x hx
  have h2 := BanachSpace.norm_add_le (R := R) (x + -y) y
  rw [show x + -y + y = x by vec R E] at h2
  have hd' : BanachSpace.norm (x + -y) ≤ (1 : R) := hd
  lin [h2, hM y hy, hd']

theorem J_TB [EM] [UC.{0}] (L : List E) : TB R (J R L) := by
  induction L with
  | nil => exact fun ε hε => ⟨[0], fun x hx => ⟨0, List.mem_singleton.2 rfl, by
      rw [show x = 0 from hx, dist_self]; exact le_of_lt' hε⟩⟩
  | cons x L ih =>
    intro ε hε
    obtain ⟨δ, hδ, rfl⟩ := halve hε
    obtain ⟨M, hM⟩ := TB_bounded ih
    obtain ⟨η, hη, hηM⟩ := exists_small hδ (BanachSpace.norm x + M)
    obtain ⟨n, hn⟩ := exists_r_lt hη
    obtain ⟨T, hT⟩ := grid (R := R) n
    obtain ⟨N, hN⟩ := ih δ hδ
    obtain ⟨P, hP⟩ := list_prod (fun (s : R) (y : E) => s • x + (1 + -s) • y) T N
    refine ⟨P, ?_⟩
    rintro _ ⟨t, t0, t1, a, ha, rfl⟩
    obtain ⟨s, hs, s0, s1, hd⟩ := hT t t0 t1
    obtain ⟨y, hy, hay⟩ := hN a ha
    refine ⟨_, hP s hs y hy, le_tr (dist_triangle _ (s • x + (1 + -s) • a) _) ?_⟩
    have h1 := dist_segment t s x a
    have h2 := dist_combo s0 s1 x a x y (by rw [dist_self]; exact le_of_lt' hδ) hay
    have h3 : (dist x a : R) ≤ BanachSpace.norm x + M := by
      have h := BanachSpace.norm_add_le (R := R) x (-a)
      rw [BanachSpace.norm_neg] at h
      exact le_tr h (by lin [hM a ha])
    have h4 := mul_le (abs_nn (t - s)) h3
    have h5 := nn_mul (nn_of_le (le_tr hd (le_of_lt' (hn n (Nat.le_refl _)))))
      (le_tr (dist_nn (R := R) x a) h3)
    have h6 : abs (t - s) * (BanachSpace.norm x + M) ≤ η * (BanachSpace.norm x + M) :=
      le_of_nn h5 (by ring)
    lin [h1, h2, h4, h6, hηM]

theorem hull_TB [EM] [UC.{0}] {A : E → Prop} (hA : IsCompact R A) : TB R (ClosedConvexHull R A) := by
  intro ε hε
  obtain ⟨ε', hε', rfl⟩ := halve hε
  obtain ⟨δ, hδ, rfl⟩ := halve hε'
  obtain ⟨L, _, hL⟩ := compact_net hA hδ
  obtain ⟨N, hN⟩ := J_TB (R := R) L δ hδ
  have hP : ∀ x, ClosedConvexHull R A x → ∀ η : R, 0 < η → ∃ y, J R L y ∧ dist x y ≤ δ + η := by
    intro x hx
    refine hx (fun x => ∀ η : R, 0 < η → ∃ y, J R L y ∧ dist x y ≤ δ + η) (closed_of fun x h η hη => ?_)
      (fun x y hx hy t t0 t1 η hη => ?_) fun x hx η hη => ?_
    · obtain ⟨θ, hθ, rfl⟩ := halve hη
      obtain ⟨z, hz, hd⟩ := h θ hθ
      obtain ⟨y, hy, hd'⟩ := hz θ hθ
      exact ⟨y, hy, by lin [dist_triangle x z y, le_of_lt' hd, hd']⟩
    · obtain ⟨x', hx', h1⟩ := hx η hη
      obtain ⟨y', hy', h2⟩ := hy η hη
      exact ⟨_, J_convex L x' y' hx' hy' t t0 t1, dist_combo t0 t1 x y x' y' h1 h2⟩
    · obtain ⟨y, hy, hd⟩ := hL x hx
      exact ⟨y, mem_J L y hy, by lin [le_of_lt' hd, le_of_lt' hη]⟩
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨y, hy, h1⟩ := hP x hx δ hδ
  obtain ⟨z, hz, h2⟩ := hN y hy
  exact ⟨z, hz, by lin [h1, h2, dist_triangle x y z, le_of_lt' hδ]⟩

/-! ### Iterated midpoints -/

inductive Tree (α : Type u) : Type u
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α

namespace Tree

variable {α : Type u}

def code (f : α → Nat) : Tree α → Nat
  | leaf a => 2 * f a
  | node s t => 2 * pair (s.code f) (t.code f) + 1

theorem code_inj {f : α → Nat} (hf : ∀ a b, f a = f b → a = b) : ∀ s t : Tree α, s.code f = t.code f → s = t
  | leaf a, leaf b, h => congrArg leaf (hf a b (Nat.eq_of_mul_eq_mul_left (by decide) h))
  | leaf _, node _ _, h => (odd_ne_even _ _ h.symm).elim
  | node _ _, leaf _, h => (odd_ne_even _ _ h).elim
  | node s t, node s' t', h => by
    have h := pair_inj (Nat.eq_of_mul_eq_mul_left (by decide) (Nat.succ.inj h) :
      pair (s.code f) (t.code f) = pair (s'.code f) (t'.code f))
    rw [code_inj hf s s' h.1, code_inj hf t t' h.2]

variable (R) in
def pt [UC.{0}] (g : α → E) : Tree α → E
  | leaf a => g a
  | node s t => (half : R) • s.pt g + (1 + -(half : R)) • t.pt g

end Tree

/-- If the points `g a` approximate `A`, then their iterated midpoints approximate the hull of `A`. -/
theorem tree_dense [EM] [UC.{0}] {A : E → Prop} {α : Type u} (g : α → E)
    (hg : ∀ x, A x → ∀ ε : R, 0 < ε → ∃ a, dist x (g a) < ε) (x : E) (hx : ClosedConvexHull R A x) :
    ∀ ε : R, 0 < ε → ∃ t : Tree α, dist x (t.pt R g) < ε := by
  have hcl : IsClosed R fun x : E => ∀ ε : R, 0 < ε → ∃ t : Tree α, dist x (t.pt R g) < ε :=
    closed_of fun x h ε hε => by
      obtain ⟨δ, hδ, rfl⟩ := halve hε
      obtain ⟨y, hy, hd⟩ := h δ hδ
      obtain ⟨t, ht⟩ := hy δ hδ
      exact ⟨t, by slin hd [le_of_lt' ht, dist_triangle x y (t.pt R g)]⟩
  refine hx _ hcl (fun x y hx hy t t0 t1 => ?_) fun x hx ε hε => (hg x hx ε hε).elim fun a ha => ⟨.leaf a, ha⟩
  have h1' : (half : R) ≤ 1 := by rw [← half_add (R := R)]; lin [half_nn (R := R)]
  have hh : (1 : R) + -half = half := by rw [← half_add (R := R)]; ring
  refine mem_of_closed hcl _ fun ε hε => ?_
  obtain ⟨η, hη, hηM⟩ := exists_small hε (dist x y + 1)
  obtain ⟨n, hn⟩ := exists_r_lt hη
  obtain ⟨s, s0, s1, hd, hs⟩ := dyadic (fun s : R => ∀ ε : R, 0 < ε → ∃ t : Tree α,
      dist (s • x + (1 + -s) • y) (t.pt R g) < ε)
    (by rw [show (0 : R) • x + (1 + -(0 : R)) • y = y by vec R E]; exact hy)
    (by rw [show (1 : R) • x + (1 + -(1 : R)) • y = x by vec R E]; exact hx)
    (fun a b ha hb ε hε => by
      obtain ⟨δ, hδ, rfl⟩ := halve hε
      obtain ⟨p, hp⟩ := ha δ hδ
      obtain ⟨q, hq⟩ := hb δ hδ
      refine ⟨.node p q, lt_of_le_of_lt' ?_ (show δ < δ + δ by slin hδ [])⟩
      have h := dist_combo half_nn h1' _ _ _ _ (le_of_lt' hp) (le_of_lt' hq)
      refine cast (congrArg (fun z => dist z _ ≤ δ) ?_) h
      calc _ = (half * a + (1 + -half) * b) • x + ((half + (1 + -half)) + -(half * a + (1 + -half) * b)) • y := by
            vec R E
        _ = _ := by rw [hh, half_add]) n t t0 t1
  refine ⟨_, hs, lt_of_le_of_lt' (dist_segment t s x y) ?_⟩
  have h1 := nn_mul (nn_of_le (le_tr hd (le_of_lt' (hn n (Nat.le_refl _))))) (dist_nn (R := R) x y)
  have h2 : abs (t - s) * dist x y ≤ η * dist x y := le_of_nn h1 (by ring)
  have h3 : η * dist x y + η ≤ ε := by
    rw [show η * dist x y + η = η * (dist x y + 1) by ring]; exact hηM
  slin hη [h2, h3]

/-! ### Compactness -/

section Compactness

variable (𝒰 : (E → Prop) → Prop)

/-- `B` is covered by finitely many members of `𝒰`. -/
def Fin' (B : E → Prop) : Prop :=
  ∃ L : List (E → Prop), (∀ U, U ∈ L → 𝒰 U) ∧ ∀ x, B x → ∃ U, U ∈ L ∧ U x

variable {𝒰}

omit [RealField R] [BanachSpace R E] in
theorem Fin'.mono {B B' : E → Prop} (h : Fin' 𝒰 B) (hB : ∀ x, B' x → B x) : Fin' 𝒰 B' :=
  h.elim fun L hL => ⟨L, hL.1, fun x hx => hL.2 x (hB x hx)⟩

omit [RealField R] [BanachSpace R E] in
theorem Fin'.union {τ : Type u} (B : τ → E → Prop) (L : List τ) (h : ∀ t, t ∈ L → Fin' 𝒰 (B t)) :
    Fin' 𝒰 fun x => ∃ t, t ∈ L ∧ B t x := by
  induction L with
  | nil => exact ⟨[], fun U h => (List.not_mem_nil h).elim, fun x ⟨t, h, _⟩ => (List.not_mem_nil h).elim⟩
  | cons t L ih =>
    obtain ⟨M, h1, h2⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨N, h3, h4⟩ := h t List.mem_cons_self
    refine ⟨N ++ M, fun U hU => (List.mem_append.1 hU).elim (h3 U) (h1 U), fun x ⟨s, hs, hx⟩ => ?_⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · obtain ⟨U, a, b⟩ := h4 x hx
      exact ⟨U, List.mem_append.2 (.inl a), b⟩
    · obtain ⟨U, a, b⟩ := h2 x ⟨s, hs, hx⟩
      exact ⟨U, List.mem_append.2 (.inr a), b⟩

variable [EM] [UC.{0}] {τ : Type u} (p : τ → E) (code : τ → Nat)

variable (R 𝒰) in
/-- `t` has the least code among all `t` for which the part of `B` in the ball about `p t` is not
finitely covered. -/
def Least (n : Nat) (B : E → Prop) (t : τ) : Prop :=
  ¬ Fin' 𝒰 (fun x => B x ∧ dist x (p t) ≤ (r n : R)) ∧
    ∀ s, ¬ Fin' 𝒰 (fun x => B x ∧ dist x (p s) ≤ (r n : R)) → code t ≤ code s

variable (R 𝒰) in
/-- The nested sets `Aₙ`. -/
def nest (C : E → Prop) : Nat → E → Prop
  | 0, x => C x
  | n + 1, x => nest C n x ∧ ∃ t, Least R 𝒰 p code n (nest C n) t ∧ dist x (p t) ≤ (r n : R)

theorem nest_anti (C : E → Prop) {m n : Nat} (h : m ≤ n) :
    ∀ x, nest R 𝒰 p code C n x → nest R 𝒰 p code C m x := by
  induction h with
  | refl => exact fun x hx => hx
  | step _ ih => exact fun x hx => ih x hx.1

theorem compact_of_TB [UC.{u}] {C : E → Prop} (hC : IsClosed R C) (hTB : TB R C)
    (hp : ∀ x, C x → ∀ ε : R, 0 < ε → ∃ t, dist x (p t) < ε)
    (hcode : ∀ s t, code s = code t → s = t) : IsCompact R C := by
  intro 𝒰 ho hc
  apply by_contra
  intro hno
  have step : ∀ n (B : E → Prop), (∀ x, B x → C x) → ¬ Fin' 𝒰 B → ∃ t, Least R 𝒰 p code n B t := by
    intro n B hBC hB
    obtain ⟨ε', hε', e⟩ := halve (r_pos (R := R) n)
    obtain ⟨δ, hδ, rfl⟩ := halve hε'
    obtain ⟨L, hL⟩ := hTB δ hδ
    obtain ⟨L', hL'⟩ := list_filter (fun y => ∃ x, C x ∧ dist x y ≤ δ) L
    obtain ⟨M, _, hM⟩ := list_choice (fun (y : E) (t : τ) => dist y (p t) ≤ δ + δ) L' fun y hy => by
      obtain ⟨x, hx, hd⟩ := ((hL' y).1 hy).2
      obtain ⟨t, ht⟩ := hp x hx δ hδ
      rw [dist_comm] at hd
      exact ⟨t, by lin [hd, le_of_lt' ht, dist_triangle y x (p t)]⟩
    have hex : ∃ t, ¬ Fin' 𝒰 (fun x => B x ∧ dist x (p t) ≤ (r n : R)) := by
      apply by_contra
      intro h
      refine hB ((Fin'.union _ M fun t _ => by_contra fun ht => h ⟨t, ht⟩).mono fun x hx => ?_)
      obtain ⟨y, hy, hd⟩ := hL x (hBC x hx)
      obtain ⟨t, ht, hd'⟩ := hM y ((hL' y).2 ⟨hy, x, hBC x hx, hd⟩)
      exact ⟨t, ht, hx, by rw [e]; lin [hd, hd', dist_triangle x y (p t), le_of_lt' hδ]⟩
    obtain ⟨t₀, h₀⟩ := hex
    obtain ⟨k, ⟨t, ht, rfl⟩, hk⟩ := exists_least
      (fun k => ∃ t, ¬ Fin' 𝒰 (fun x => B x ∧ dist x (p t) ≤ (r n : R)) ∧ k = code t) ⟨_, t₀, h₀, rfl⟩
    exact ⟨t, ht, fun s hs => hk _ ⟨s, hs, rfl⟩⟩
  have sub : ∀ n x, nest R 𝒰 p code C n x → C x := fun n => nest_anti p code C (Nat.zero_le n)
  have bad : ∀ n, ¬ Fin' 𝒰 (nest R 𝒰 p code C n) := by
    intro n
    induction n with
    | zero => exact hno
    | succ n ih =>
      obtain ⟨t, ht⟩ := step n _ (sub n) ih
      exact fun h => ht.1 (h.mono fun x hx => ⟨hx.1, t, ht, hx.2⟩)
  have uniq : ∀ n, ∃ t, Least R 𝒰 p code n (nest R 𝒰 p code C n) t ∧
      ∀ s, Least R 𝒰 p code n (nest R 𝒰 p code C n) s → s = t := fun n => by
    obtain ⟨t, ht⟩ := step n _ (sub n) (bad n)
    exact ⟨t, ht, fun s hs => hcode _ _ (Nat.le_antisymm (hs.2 t ht.1) (ht.2 s hs.1))⟩
  have hx : ∃ x : Nat → E, ∀ n y, nest R 𝒰 p code C (n + 1) y → dist y (x n) ≤ (r n : R) :=
    ⟨fun n => p (the _ (uniq n)).1, fun n y ⟨_, t, ht, hd⟩ => by
      show dist y (p (the _ (uniq n)).1) ≤ _
      rw [← hcode _ _ (Nat.le_antisymm (ht.2 _ (the _ (uniq n)).2.1) ((the _ (uniq n)).2.2 t ht.1))]
      exact hd⟩
  obtain ⟨x, hx⟩ := hx
  have ne : ∀ n, ∃ y, nest R 𝒰 p code C n y := fun n => by_contra fun h =>
    bad n ⟨[], fun U h => (List.not_mem_nil h).elim, fun y hy => (h ⟨y, hy⟩).elim⟩
  obtain ⟨z, hz⟩ := BanachSpace.complete (R := R) x fun ε hε => by
    obtain ⟨δ, hδ, rfl⟩ := halve hε
    obtain ⟨N, hN⟩ := exists_r_lt hδ
    refine ⟨N, fun m n hm hn => ?_⟩
    obtain ⟨y, hy⟩ := ne (max m n + 1)
    have h1 := hx m y (nest_anti p code C (Nat.succ_le_succ (Nat.le_max_left m n)) y hy)
    have h2 := hx n y (nest_anti p code C (Nat.succ_le_succ (Nat.le_max_right m n)) y hy)
    have h3 := dist_triangle (R := R) (x m) y (x n)
    rw [dist_comm (x m) y] at h3
    show dist (x m) (x n) < _
    slin (hN m hm) [le_of_lt' (hN n hn), h1, h2, h3]
  have near : ∀ ε : R, 0 < ε → ∃ n, ∀ y, nest R 𝒰 p code C n y → dist z y < ε := fun ε hε => by
    obtain ⟨δ, hδ, rfl⟩ := halve hε
    obtain ⟨N, hN⟩ := exists_r_lt hδ
    obtain ⟨M, hM⟩ := hz δ hδ
    refine ⟨max N M + 1, fun y hy => ?_⟩
    have h1 := hx _ y hy
    have h2 := hN _ (Nat.le_max_left N M)
    have h3 : dist (x (max N M)) z < δ := hM _ (Nat.le_max_right N M)
    have h4 := dist_triangle (R := R) z (x (max N M)) y
    rw [dist_comm z (x (max N M)), dist_comm (x (max N M)) y] at h4
    slin h2 [h1, le_of_lt' h3, h4]
  have hzC : C z := mem_of_closed hC z fun ε hε => by
    obtain ⟨n, hn⟩ := near ε hε
    obtain ⟨y, hy⟩ := ne n
    exact ⟨y, sub n y hy, hn y hy⟩
  obtain ⟨U, hU, hzU⟩ := hc z hzC
  obtain ⟨ε, hε, hb⟩ := ho U hU z hzU
  obtain ⟨n, hn⟩ := near ε hε
  exact bad n ⟨[U], fun V hV => (List.mem_singleton.1 hV) ▸ hU,
    fun y hy => ⟨U, List.mem_singleton.2 rfl, hb y (hn y hy)⟩⟩

end Compactness

end Banach

/-- **(3) ⇒ (1).** -/
theorem mazur_of_separable [EM] [UC.{0}] [UC.{u}] (hS : CompactSeparable.{u} R) : MazurTheorem.{u} R := by
  intro E _ A hA
  obtain ⟨S, ⟨f, hf⟩, hd⟩ := hS {x // A x} (compact_subtype hA)
  let g : {x : {x // A x} // S x} → E := fun a => a.1.1
  refine compact_of_TB (fun t => Tree.pt R g t) (Tree.code fun a => f a.1) (hull_closed A) (hull_TB hA)
    (tree_dense g fun x hx ε hε => ?_)
    (Tree.code_inj fun a b h => Subtype.ext (hf a.1 b.1 a.2 b.2 h))
  obtain ⟨y, hy, h⟩ := hd ⟨x, hx⟩ ε hε
  exact ⟨⟨y, hy⟩, h⟩

end MazurZF
