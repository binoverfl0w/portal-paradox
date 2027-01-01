/-
  The portal paradox: does the cube plop (A) or fly out (B)?

  The entrance portal slams down at speed `v` onto a resting cube of height `L`.
  Cut the cube into slices. Slice `h` is the one at distance `h` below the top,
  so slice `0` goes through first and slice `L` goes last.

  `out h t` is where slice `h` is at time `t` in the exit room, measured
  outward along the exit portal's axis. Time 0 is when the portal touches the top.

  What is assumed, all of it listed in `Slam` below:
    the setup     the cube is at rest, the entrance comes down at a steady `v`,
                  and the exit moves at a steady `e` (in the paradox, `e = 0`);
    three rules   a portal is a doorway, the cube keeps its shape,
                  and nothing touches the cube once it is out.
  Gravity and air are left out.

  No slice is ever assumed to have speed `v` in the exit room: that is what
  gets proved. `K` is any ordered field. Both ℚ and ℝ have been checked.
-/

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

structure Slam (K : Type) [Lean.Grind.Field K] [LE K] [LT K] where
  L : K                     -- height of the cube
  v : K                     -- speed of the entrance portal
  e : K                     -- velocity of the exit portal in its own room
  T : K                     -- the moment the last slice goes through
  L_pos : 0 < L
  v_pos : 0 < v
  T_def : v * T = L
  gate : K → K              -- height of the entrance at time `t`
  cube : K → K → K          -- height of slice `h` at time `t`, before it goes through
  out : K → K → K           -- place of slice `h` at time `t`, after it went through
  /-- Setup: the entrance starts at the top of the cube and comes down steadily. -/
  steady : ∀ t, 0 ≤ t → t ≤ T → gate t = L - v * t
  /-- Setup: the cube is at rest. Until the entrance gets to it, a slice stays put. -/
  at_rest : ∀ h t, 0 ≤ h → h ≤ L → v * t ≤ h → cube h t = L - h
  /-- A portal is a doorway: the moment the entrance is where slice `h` is,
      that slice is at the exit. -/
  meets : ∀ h t, 0 ≤ h → h ≤ L → 0 ≤ t → t ≤ T → v * t ≤ h → gate t = cube h t →
    out h t = e * t
  /-- The cube is not squashed or stretched: slices that are both through
      are as far apart as they always were. -/
  rigid : ∀ h k t, 0 ≤ h → h ≤ k → k ≤ L → k ≤ v * t → out h t - out k t = k - h
  /-- Newton's first law: a slice moving steadily up to time `T`, when the cube
      is fully out and nothing touches it, keeps moving the same way. -/
  inertia : ∀ h u s, 0 ≤ h → h ≤ L → s < T → h ≤ v * s →
    (∀ t, s ≤ t → t ≤ T → out h t = out h s + u * (t - s)) →
    ∀ t, T ≤ t → out h t = out h T + u * (t - T)

namespace Slam

/-- Multiplying by the positive speed `v` keeps order. -/
theorem mono (S : Slam K) {a b : K} (h : a ≤ b) : S.v * a ≤ S.v * b :=
  Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h (by have := S.v_pos; grind)

/-- The doorway rule in short form: the entrance has come down by `v * t = h`
    exactly when it is at slice `h`. This is where the setup is used. -/
theorem doorway (S : Slam K) (h t : K) (h0 : 0 ≤ h) (hL : h ≤ S.L) (ht : S.v * t = h) :
    S.out h t = S.e * t := by
  have hv := S.v_pos
  have hT := S.T_def
  have t0 : 0 ≤ t := by
    have : ¬ t < 0 := fun c => by
      have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left c hv
      grind
    grind
  have tT : t ≤ S.T := by
    have : ¬ S.T < t := fun c => by
      have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left c hv
      grind
    grind
  have g := S.steady t t0 tT
  have c := S.at_rest h t h0 hL (by grind)
  exact S.meets h t h0 hL t0 tT (by grind) (by grind)

/-- While the cube is coming through, its slices already move at `v + e`. -/
theorem during (S : Slam K) (h t : K) (h0 : 0 ≤ h) (ht : h ≤ S.v * t)
    (tL : S.v * t ≤ S.L) : S.out h t = (S.v + S.e) * t - h := by
  have a := S.doorway (S.v * t) t (by grind) tL rfl
  have b := S.rigid h (S.v * t) t h0 ht tL (by grind)
  grind

theorem T_pos (S : Slam K) : 0 < S.T := by
  have h1 := S.L_pos
  have h2 := S.T_def
  have h3 : ¬ S.T ≤ 0 := fun h => by have := S.mono h; grind
  grind

/-- Afterwards the top slice coasts at `v + e`. -/
theorem after_top (S : Slam K) (t : K) (ht : S.T ≤ t) :
    S.out 0 t = (S.v + S.e) * t := by
  have hT := S.T_def
  have hL := S.L_pos
  have hT0 := S.T_pos
  have d0 := S.during 0 0 (by grind) (by grind) (by grind)
  have dT := S.during 0 S.T (by grind) (by grind) (by grind)
  have := S.inertia 0 (S.v + S.e) 0 (by grind) (by grind) hT0 (by grind)
    (fun r r0 rT => by
      have m0 := S.mono r0
      have mT := S.mono rT
      have := S.during 0 r (by grind) (by grind) (by grind)
      grind) t ht
  grind

/-- Main theorem: from the moment it is through, every slice is at
    `(v + e) * t - h` for all time, so the cube moves at exactly `v + e`. -/
theorem position (S : Slam K) (h t : K) (h0 : 0 ≤ h) (hL : h ≤ S.L)
    (ht : h ≤ S.v * t) : S.out h t = (S.v + S.e) * t - h := by
  have hT := S.T_def
  rcases Std.le_total (a := t) (b := S.T) with le | ge
  · have := S.mono le
    exact S.during h t h0 ht (by grind)
  · have := S.mono ge
    have top := S.after_top t ge
    have r := S.rigid 0 h t (by grind) h0 hL ht
    grind

/-- **B.** With a still exit portal, the whole cube leaves at the piston's speed. -/
theorem B (S : Slam K) (still : S.e = 0) (h t₁ t₂ : K) (h0 : 0 ≤ h) (hL : h ≤ S.L)
    (h₁ : S.T ≤ t₁) (h₂ : S.T ≤ t₂) :
    S.out h t₂ - S.out h t₁ = S.v * (t₂ - t₁) := by
  have hT := S.T_def
  have m₁ := S.mono h₁
  have m₂ := S.mono h₂
  have p₁ := S.position h t₁ h0 hL (by grind)
  have p₂ := S.position h t₂ h0 hL (by grind)
  grind

/-- **Never at rest.** With a still exit portal, every slice that is through is strictly
    further out at every later moment. So A fails for each slice and at every instant. -/
theorem never_rests (S : Slam K) (still : S.e = 0) (h t₁ t₂ : K) (h0 : 0 ≤ h) (hL : h ≤ S.L)
    (ht : h ≤ S.v * t₁) (later : t₁ < t₂) : S.out h t₁ < S.out h t₂ := by
  have m := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left later S.v_pos
  have p₁ := S.position h t₁ h0 hL ht
  have p₂ := S.position h t₂ h0 hL (by grind)
  have z : S.v + S.e = S.v := by grind
  rw [z] at p₁ p₂
  rw [p₁, p₂]
  grind

/-- **Not A.** In particular, the front of the cube does not stay where it was at `T`. -/
theorem not_A (S : Slam K) (still : S.e = 0) :
    ¬ ∀ t, S.T ≤ t → S.out 0 t = S.out 0 S.T := by
  intro plop
  have hL := S.L_pos
  have hT := S.T_def
  have moved := S.never_rests still 0 S.T (S.T + 1) (by grind) (by grind) (by grind) (by grind)
  have stayed := plop (S.T + 1) (by grind)
  grind

/-- **The hula hoop.** If the exit moves back as fast as the entrance comes down,
    the very same rules give a plop: the cube never moves. -/
theorem hoop (S : Slam K) (moving : S.e = -S.v) (h t : K) (h0 : 0 ≤ h) (hL : h ≤ S.L)
    (ht : h ≤ S.v * t) : S.out h t = -h := by
  have := S.position h t h0 hL ht
  grind

/-- The assumptions do not contradict each other: a world obeying them exists
    for every cube height, piston speed and exit velocity. -/
def world (L v e : K) (hL : 0 < L) (hv : 0 < v) : Slam K where
  L := L
  v := v
  e := e
  T := L / v
  L_pos := hL
  v_pos := hv
  T_def := by grind
  gate t := L - v * t
  cube h _ := L - h
  out h t := (v + e) * t - h
  steady := by intros; rfl
  at_rest := by intros; rfl
  meets := by intros; grind
  rigid := by intros; grind
  inertia := by
    intro h u s _ _ hs _ steady t _
    have := steady (L / v) (by grind) (by grind)
    have : (v + e - u) * (L / v - s) = 0 := by grind
    have : v + e = u := by grind
    grind

end Slam

#print axioms Slam.B
#print axioms Slam.never_rests
#print axioms Slam.not_A
#print axioms Slam.hoop
#print axioms Slam.world

/-!
  ## Checks: is every assumption needed?
  The file above, followed by worlds in which one assumption is missing and A is possible.
-/
section Probes

/-- The three rules on their own. `Doorway` is the short form, with the setup worked in. -/
def Doorway (L v e : K) (out : K → K → K) : Prop :=
  ∀ h t, 0 ≤ h → h ≤ L → v * t = h → out h t = e * t
def Rigid (L v : K) (out : K → K → K) : Prop :=
  ∀ h k t, 0 ≤ h → h ≤ k → k ≤ L → k ≤ v * t → out h t - out k t = k - h
def Inertia (L v T : K) (out : K → K → K) : Prop :=
  ∀ h u s, 0 ≤ h → h ≤ L → s < T → h ≤ v * s →
    (∀ t, s ≤ t → t ≤ T → out h t = out h s + u * (t - s)) →
    ∀ t, T ≤ t → out h t = out h T + u * (t - T)
/-- A, for the whole cube: no slice moves once the cube is out. -/
def Plop (L T : K) (out : K → K → K) : Prop :=
  ∀ h t, 0 ≤ h → h ≤ L → T ≤ t → out h t = out h T

/-- With the setup of the paradox, the predicates make a `Slam`. -/
def build (L v e T : K) (out : K → K → K) (hL : 0 < L) (hv : 0 < v) (hT : v * T = L)
    (d : Doorway L v e out) (r : Rigid L v out) (i : Inertia L v T out) : Slam K :=
  { L, v, e, T, L_pos := hL, v_pos := hv, T_def := hT, out
    gate := fun t => L - v * t
    cube := fun h _ => L - h
    steady := by intros; rfl
    at_rest := by intros; rfl
    meets := fun h t h0 h1 _ _ _ g => d h t h0 h1 (by grind)
    rigid := r
    inertia := i }

/-- All three rules and a still exit: no plop. -/
theorem all_three (L v T : K) (out : K → K → K) (hL : 0 < L) (hv : 0 < v) (hT : v * T = L)
    (d : Doorway L v 0 out) (r : Rigid L v out) (i : Inertia L v T out) : ¬ Plop L T out :=
  fun p => (build L v 0 T out hL hv hT d r i).not_A rfl fun t ht => p 0 t (by grind) (by grind) ht

/-- Without `doorway` a plop is possible. -/
theorem drop_doorway (L v T : K) : ∃ out, Rigid L v out ∧ Inertia L v T out ∧ Plop L T out := by
  refine ⟨fun h _ => -h, ?_, ?_, ?_⟩
  · intro h k t _ _ _ _; grind
  · intro h u s _ _ hs _ st t _
    have := st T (by grind) (by grind)
    have : u * (T - s) = 0 := by grind
    have : u = 0 := by grind
    grind
  · intro h t _ _ _; rfl

/-- Without `rigid` a plop is possible: every slice stays in the door. -/
theorem drop_rigid (L v T : K) : ∃ out, Doorway L v 0 out ∧ Inertia L v T out ∧ Plop L T out := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
  · intro h t _ _ _; grind
  · intro h u s _ _ hs _ st t _
    have := st T (by grind) (by grind)
    have : u * (T - s) = 0 := by grind
    have : u = 0 := by grind
    grind
  · intro h t _ _ _; rfl

open Classical in
/-- Without `inertia` a plop is possible: the cube comes out at `v` and stops dead. -/
theorem drop_inertia (L v T : K) (hv : 0 < v) (hT : v * T = L) :
    ∃ out, Doorway L v 0 out ∧ Rigid L v out ∧ Plop L T out := by
  refine ⟨fun h t => if t ≤ T then v * t - h else v * T - h, ?_, ?_, ?_⟩
  · intro h t h0 hL e
    have : t ≤ T := by
      have h3 : ¬ T < t := fun c => by
        have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left c hv
        grind
      grind
    simp only [this, ite_true]; grind
  · intro h k t _ _ _ _; dsimp only; split <;> grind
  · intro h t _ _ ht; dsimp only; split <;> grind

/-- Without a still exit a plop is possible, with all three rules kept. -/
theorem drop_still (L v : K) (hL : 0 < L) (hv : 0 < v) :
    ∃ S : Slam K, S.L = L ∧ S.v = v ∧ Plop S.L S.T S.out := by
  refine ⟨Slam.world L v (-v) hL hv, rfl, rfl, ?_⟩
  intro h t _ _ _; simp only [Slam.world]; grind

/-- The rules leave no freedom: two worlds with the same numbers agree on every slice that is through. -/
theorem unique (S R : Slam K) (a : S.L = R.L) (b : S.v = R.v) (c : S.e = R.e) (h t : K)
    (h0 : 0 ≤ h) (hL : h ≤ S.L) (ht : h ≤ S.v * t) : S.out h t = R.out h t := by
  have := S.position h t h0 hL ht
  have := R.position h t h0 (by grind) (by grind)
  grind
end Probes

#print axioms drop_doorway
#print axioms drop_rigid
#print axioms drop_inertia
#print axioms drop_still
#print axioms unique
