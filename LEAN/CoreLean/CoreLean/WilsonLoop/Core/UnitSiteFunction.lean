module

public import CoreLean.NearDataSecond
public import CoreLean.ShortestExists

/-!
# Functions on the sites with bounds in a unit, and their images under analytic maps

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:third-pair`(iii).  A field in
the unit `a_h` is bounded with its first differences and the modulus of these.  Written with the
ratio `q = a₀ / a_h`, a function `f` on the sites has size `m` near `x` if `‖f‖ ≤ m`,
`‖∂_ν f‖ ≤ q m` for the differences along the bonds, and
`‖∂_ν f(z) - ∂_ν f(x)‖ ≤ q m (q |z - x|₁)^β`.  Such a function may be composed with a map which has
bounded first and second derivatives, and a field `a₀ T = q (a_h T)` in an exponent may be divided
by `q` again, since the maps `(Y, Z) ↦ q⁻¹ F(Y, qZ)` with `F(Y, 0) = 0` have bounded derivatives,
uniformly in `q`.

## Main definitions

* `IsUnitFunctionAt q β r x f m`: `f` has the size `m` within `r` of `x`.
* `IsSecondOrderOn H C ρ`: `H(0) = 0`, and the first and second differences of `H` in the ball of
  radius `ρ` are bounded with the constant `C`.

## Main statements

* `IsUnitFunctionAt.comp`: the composition.
* `IsUnitFunctionAt.smul`: the product with a scalar function of order one.
* `exists_isSecondOrderOn_scaled`: the maps `(Y, Z) ↦ q⁻¹ F(Y, qZ)`, `0 < q ≤ 1`, satisfy
  `IsSecondOrderOn` with the same constants.

## References

* Core, the proof of `prop:third-pair`(iii).
-/

@[expose] public section

open Finset Metric

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports

/-! ### Maps with bounded second differences -/

section SecondOrder

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]

/-- **A map with bounded first and second differences** in the ball of radius `ρ`, which vanishes at
zero. -/
structure IsSecondOrderOn (H : E → F) (C ρ : ℝ) : Prop where
  map_zero : H 0 = 0
  lipschitz : ∀ v w, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ → ‖H v - H w‖ ≤ C * ‖v - w‖
  second_diff_le : ∀ v v' w w', ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ → ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ →
    ‖(H v' - H v) - (H w' - H w)‖ ≤ C * (‖(v' - v) - (w' - w)‖ + ‖v - w‖ * ‖v' - v‖)

/-- `‖H(v)‖ ≤ C‖v‖`. -/
theorem IsSecondOrderOn.norm_le {H : E → F} {C ρ : ℝ} (h : IsSecondOrderOn H C ρ) {v : E}
    (hv : ‖v‖ ≤ ρ) : ‖H v‖ ≤ C * ‖v‖ := by
  simpa [h.map_zero] using h.lipschitz v 0 hv (by simpa using (norm_nonneg v).trans hv)

variable [NormedSpace ℂ E] [NormedSpace ℂ E'] [NormedSpace ℂ F] [CompleteSpace F]

/-- An analytic map which vanishes at zero and is bounded in a ball has bounded first and second
differences in the ball of a quarter of the radius. -/
theorem isSecondOrderOn_of_analyticOnNhd {H : E → F} {M R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1)
    (ha : AnalyticOnNhd ℂ H (ball 0 R)) (hb : ∀ v ∈ ball (0 : E) R, ‖H v‖ ≤ M) (h₀ : H 0 = 0) :
    IsSecondOrderOn H (10 * M / R ^ 2) (R / 4) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_ball_self hR))
  have hRR : R ^ 2 ≤ R := by nlinarith
  have hC : 2 * M / R ≤ 2 * M / R ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hRR
  have hsplit : 10 * M / R ^ 2 = 2 * M / R ^ 2 + 8 * M / R ^ 2 := by ring
  have h₈ : 0 ≤ 8 * M / R ^ 2 := by positivity
  have mem {v : E} (hv : v ∈ closedBall (0 : E) (R / 4)) : v ∈ ball (0 : E) R :=
    closedBall_subset_ball (by linarith) hv
  have nrm {v : E} (hv : v ∈ closedBall (0 : E) (R / 4)) : ‖v‖ ≤ R / 4 := by simpa using hv
  refine ⟨h₀, fun v w hv hw ↦ ?_, fun v v' w w' hv hv' hw hw' ↦ ?_⟩
  · refine (CauchyBanach.norm_sub_le_of_ball hR ha.differentiableOn hb (by linarith)
      (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith
  · have key := CauchyBanach.second_diff_le (F := H) (convex_closedBall (0 : E) (R / 4))
      (fun x hx ↦ (ha x (mem hx)).differentiableAt)
      (fun x hx ↦ (ha.fderiv x (mem hx)).differentiableAt)
      (fun x hx ↦ CauchyBanach.norm_fderiv_le hR ha.differentiableOn hb (by linarith [nrm hx]))
      (fun x hx ↦ CauchyBanach.norm_fderiv2_le hR ha hb (nrm hx))
      (x₁ := w) (x₂ := v) (x₃ := w') (x₄ := v') (by simpa) (by simpa) (by simpa) (by simpa)
    have e₁ : (H v' - H v) - (H w' - H w) = H v' - H v - H w' + H w := by abel
    have e₂ : (v' - v) - (w' - w) = v' - v - w' + w := by abel
    rw [e₁, e₂]
    refine key.trans ?_
    set s := ‖v' - v - w' + w‖
    set d := ‖v' - v‖
    have hs : 0 ≤ s := norm_nonneg _
    have hd : 0 ≤ d := norm_nonneg _
    have hd₁ : d ≤ 1 := (norm_sub_le _ _).trans (by linarith)
    have hmax : max ‖v - w‖ ‖v' - w'‖ ≤ ‖v - w‖ + s := by
      refine max_le (le_add_of_nonneg_right hs) ?_
      have : v' - w' = (v - w) + (v' - v - w' + w) := by abel
      rw [this]
      exact norm_add_le _ _
    have h₁ : max ‖v - w‖ ‖v' - w'‖ * d ≤ ‖v - w‖ * d + s := by
      have := mul_le_mul_of_nonneg_right hmax hd
      have := mul_le_mul_of_nonneg_left hd₁ hs
      linarith
    have h₂ : 8 * M / R ^ 2 * max ‖v - w‖ ‖v' - w'‖ * d ≤ 8 * M / R ^ 2 * (‖v - w‖ * d + s) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ h₈
    have h₃ : 2 * M / R * s ≤ 2 * M / R ^ 2 * s := mul_le_mul_of_nonneg_right hC hs
    have h₄ : 0 ≤ 2 * M / R ^ 2 * (‖v - w‖ * d) := by positivity
    rw [hsplit]
    linarith

/-- **The maps `(Y, Z) ↦ q⁻¹F(Y, qZ)`, `0 < q ≤ 1`, have bounded first and second differences,
uniformly in `q`**, for a map `F` which is analytic at zero with `F(Y, 0) = 0` near zero (Core, the
proof of `prop:third-pair`(iii), "up to terms of the second order in `a₀`"). -/
theorem exists_isSecondOrderOn_scaled {f : E × E' → F} (hf : AnalyticAt ℂ f 0)
    (h₀ : ∀ᶠ Y in 𝓝 (0 : E), f (Y, 0) = 0) :
    ∃ C > 0, ∃ ρ > 0, ρ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ 1 →
      IsSecondOrderOn (fun v : E × E' ↦ (q : ℂ)⁻¹ • f (v.1, (q : ℂ) • v.2)) C ρ := by
  obtain ⟨R₁, hR₁, han⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  obtain ⟨R₂, hR₂, hbd⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.continuousAt.norm.eventually_lt_const (lt_add_one ‖f 0‖))
  obtain ⟨R₃, hR₃, hz⟩ := Metric.eventually_nhds_iff_ball.1 h₀
  set M := ‖f 0‖ + 1 with hM
  have hM₀ : 0 < M := by positivity
  set R := min (min R₁ R₂) (min R₃ 1) with hRdef
  have hR : 0 < R := by positivity
  have hR₁' : R ≤ R₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hR₂' : R ≤ R₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hR₃' : R ≤ R₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hR₄' : R ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have ha : AnalyticOnNhd ℂ f (ball 0 R) := fun v hv ↦ han v (ball_subset_ball hR₁' hv)
  have hb : ∀ v ∈ ball (0 : E × E') R, ‖f v‖ ≤ M := fun v hv ↦
    (hbd v (ball_subset_ball hR₂' hv)).le
  refine ⟨10 * M / (R / 2) ^ 2, by positivity, R / 2 / 4, by positivity, by linarith,
    fun q hq hq₁ ↦ ?_⟩
  have hqn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
  have scale {v : E × E'} (hv : ‖v‖ < R / 2) : ‖(v.1, (q : ℂ) • v.2)‖ < R / 2 := by
    rw [Prod.norm_mk, norm_smul, hqn]
    refine max_lt ((norm_fst_le v).trans_lt hv) ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hq₁).trans_lt ((norm_snd_le v).trans_lt hv)
  refine isSecondOrderOn_of_analyticOnNhd (by positivity) (by linarith) (fun v hv ↦ ?_)
    (fun v hv ↦ ?_) ?_
  · have hv' := scale (by simpa using hv)
    have h₁ : AnalyticAt ℂ (fun v : E × E' ↦ (v.1, (q : ℂ) • v.2)) v :=
      AnalyticAt.prod analyticAt_fst (analyticAt_snd.const_smul (c := (q : ℂ)))
    exact ((ha _ (by simpa using hv'.trans (by linarith))).comp_of_eq h₁ rfl).const_smul
  · have hv₀ : ‖v‖ < R / 2 := by simpa using hv
    have hv' := scale hv₀
    have hv₁ : ‖((v.1, 0) : E × E')‖ ≤ R / 2 := by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      exact (norm_fst_le v).trans hv₀.le
    have key := CauchyBanach.norm_sub_le_of_ball hR ha.differentiableOn hb hv₁ hv'.le
    have hz₁ : f (v.1, 0) = 0 := hz v.1 (ball_subset_ball hR₃'
      (by simpa using (norm_fst_le v).trans_lt (hv₀.trans (by linarith))))
    rw [hz₁, sub_zero] at key
    have e : ‖((v.1, (q : ℂ) • v.2) : E × E') - (v.1, 0)‖ ≤ q * (R / 2) := by
      rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero,
        max_eq_right (norm_nonneg _), norm_smul, hqn]
      exact mul_le_mul_of_nonneg_left ((norm_snd_le v).trans hv₀.le) hq.le
    rw [norm_smul, norm_inv, hqn, inv_mul_le_iff₀ hq]
    calc _ ≤ 2 * M / R * (q * (R / 2)) := key.trans (mul_le_mul_of_nonneg_left e (by positivity))
      _ = q * M := by field_simp
  · change (q : ℂ)⁻¹ • f ((0 : E), (q : ℂ) • (0 : E')) = 0
    rw [smul_zero, hz 0 (mem_ball_self hR₃), smul_zero]

end SecondOrder

/-! ### Functions on the sites -/

variable {n : ℕ} [NeZero n] {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {q β m m' : ℝ} {r : ℕ} {x : Site n} {f : Site n → E}

/-- **The change of a function on the sites along a shortest path**: `‖f(z) - f(x)‖ ≤ δ |z - x|₁` if
the differences of `f` along the bonds which leave the sites on the shortest paths from `x` to `z`
are at most `δ`. -/
theorem norm_sub_le_of_forall_between {δ : ℝ} {x z : Site n}
    (h : ∀ p, d1 x p + d1 p z = d1 x z → ∀ ν, ‖f (p + unit _ ν) - f p‖ ≤ δ) :
    ‖f z - f x‖ ≤ d1 x z * δ := by
  obtain ⟨γ, hγ⟩ := Transports.exists_shortest x z
  have key : ∀ (γ : List (Bond n)) (s : Site n), IsPath s γ →
      (∀ b ∈ γ, ‖f b.plus - f b.site‖ ≤ δ) → ‖f (pend s γ) - f s‖ ≤ γ.length * δ := by
    intro γ
    induction γ with
    | nil => intro s _ _; simp [pend]
    | cons b γ ih =>
      intro s hs hb
      obtain ⟨rfl, hs⟩ := hs
      have h₁ := ih b.plus hs fun b' hb' ↦ hb b' (List.mem_cons_of_mem _ hb')
      have h₂ := hb b List.mem_cons_self
      rw [pend, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f b.plus) _).trans (add_le_add h₁ h₂)
  have := key γ x hγ.1 fun b hb ↦ by
    obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
    obtain ⟨p, μ, s⟩ := b
    cases s with
    | true => simpa [Bond.plus] using h p (by simpa using h₁) μ
    | false =>
      have e := h (p - unit _ μ) (by simpa [Bond.plus] using h₂) μ
      rw [sub_add_cancel, norm_sub_rev] at e
      simpa [Bond.plus] using e
  rwa [hγ.2.1, hγ.2.2] at this

/-- **The change of a function on the sites within a ball** (`LipSteps.lip_of_steps` for the
differences in a ball only): `‖f(z) - f(x)‖ ≤ δ |z - x|₁` if the differences of `f` along the bonds
which leave the sites not farther from `x` than `z` are at most `δ`. -/
theorem norm_sub_le_of_forall_add_unit {δ : ℝ} {x z : Site n}
    (h : ∀ p, d1 x p ≤ d1 x z → ∀ ν, ‖f (p + unit _ ν) - f p‖ ≤ δ) :
    ‖f z - f x‖ ≤ d1 x z * δ :=
  norm_sub_le_of_forall_between fun p hp ↦ h p (Nat.le.intro hp)

/-- **A function on the sites has the size `m` within `r` of `x`**, in the unit `1/q` with the
exponent `β`: it is bounded by `m`, its differences along the bonds by `q m`, and the increments of
these from `x` to `z` by `q m (q |z - x|₁)^β`. -/
structure IsUnitFunctionAt (q β : ℝ) (r : ℕ) (x : Site n) (f : Site n → E) (m : ℝ) : Prop where
  norm_le : ∀ p, d1 x p ≤ r → ‖f p‖ ≤ m
  diff_le : ∀ p, d1 x p ≤ r → ∀ ν, ‖f (p + unit _ ν) - f p‖ ≤ q * m
  diff_sub_le : ∀ z, d1 x z ≤ r → ∀ ν,
    ‖(f (z + unit _ ν) - f z) - (f (x + unit _ ν) - f x)‖ ≤ q * m * (q * d1 x z) ^ β

namespace IsUnitFunctionAt

theorem nonneg (H : IsUnitFunctionAt q β r x f m) : 0 ≤ m :=
  (norm_nonneg _).trans (H.norm_le x (by simp [Transports.d1_self]))

omit [NeZero n] in
theorem mono (H : IsUnitFunctionAt q β r x f m) (hq : 0 ≤ q) (hm : m ≤ m') :
    IsUnitFunctionAt q β r x f m' where
  norm_le p hp := (H.norm_le p hp).trans hm
  diff_le p hp ν := (H.diff_le p hp ν).trans (mul_le_mul_of_nonneg_left hm hq)
  diff_sub_le z hz ν := (H.diff_sub_le z hz ν).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hq) (by positivity))

/-- The bounds read the function at the sites within `r` of `x` and at their neighbours. -/
theorem congr (H : IsUnitFunctionAt q β r x f m) {g : Site n → E}
    (h : ∀ p, d1 x p ≤ r → g p = f p ∧ ∀ ν, g (p + unit _ ν) = f (p + unit _ ν)) :
    IsUnitFunctionAt q β r x g m := by
  obtain ⟨h₁, h₂⟩ := h x (by simp [Transports.d1_self])
  refine ⟨fun p hp ↦ (h p hp).1 ▸ H.norm_le p hp, fun p hp ν ↦ ?_, fun z hz ν ↦ ?_⟩
  · rw [(h p hp).1, (h p hp).2 ν]
    exact H.diff_le p hp ν
  · rw [h₁, h₂, (h z hz).1, (h z hz).2 ν]
    exact H.diff_sub_le z hz ν

/-- The function at the neighbours of the sites within `r` of `x`. -/
theorem norm_add_unit_le (H : IsUnitFunctionAt q β r x f m) (hq : q ≤ 1) {p : Site n}
    (hp : d1 x p ≤ r) (ν : Fin 4) : ‖f (p + unit _ ν)‖ ≤ 2 * m := by
  have h₁ := H.norm_le p hp
  have h₂ := (H.diff_le p hp ν).trans (mul_le_of_le_one_left H.nonneg hq)
  have h₃ := norm_add_le (f (p + unit _ ν) - f p) (f p)
  rw [sub_add_cancel] at h₃
  linarith

/-- The function is Lipschitz continuous. -/
theorem norm_sub_le (H : IsUnitFunctionAt q β r x f m) {z : Site n} (hz : d1 x z ≤ r) :
    ‖f z - f x‖ ≤ q * d1 x z * m :=
  (norm_sub_le_of_forall_add_unit fun p hp ν ↦ H.diff_le p (hp.trans hz) ν).trans_eq (by ring)

/-- The distances in the unit are at most one. -/
theorem _root_.CoreLean.WilsonLoop.unitDistance_le_rpow (hq : 0 ≤ q) (hqr : q * r ≤ 1)
    (hβ₁ : β ≤ 1) {d : ℕ} (hd : d ≤ r) : q * d ≤ (q * d) ^ β :=
  Real.self_le_rpow_of_le_one (by positivity)
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hq).trans hqr) hβ₁

/-- A function on the sites with bounded second differences has the size of its bounds everywhere,
with every exponent `β ≤ 1`. -/
theorem of_forall (hq : 0 ≤ q) (hqr : q * r ≤ 1) (hβ₁ : β ≤ 1) (hm : 0 ≤ m)
    (h₀ : ∀ p, ‖f p‖ ≤ m) (h₁ : ∀ p ν, ‖f (p + unit _ ν) - f p‖ ≤ q * m)
    (h₂ : ∀ p μ ν, ‖(f (p + unit _ μ + unit _ ν) - f (p + unit _ μ)) -
      (f (p + unit _ ν) - f p)‖ ≤ q * (q * m)) : IsUnitFunctionAt q β r x f m where
  norm_le p _ := h₀ p
  diff_le p _ := h₁ p
  diff_sub_le z hz ν := by
    refine (norm_sub_le_of_forall_add_unit (f := fun p ↦ f (p + unit _ ν) - f p)
      fun p _ μ ↦ h₂ p μ ν).trans ?_
    calc _ = q * m * (q * d1 x z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (unitDistance_le_rpow hq hqr hβ₁ hz) (by positivity)

/-- **The composition with a map with bounded second differences** (Core, the proof of
`prop:third-pair`(iii)). -/
theorem comp {H : E → F} {C ρ : ℝ} (hf : IsUnitFunctionAt q β r x f m)
    (hH : IsSecondOrderOn H C ρ) (hC : 0 ≤ C) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hqr : q * r ≤ 1)
    (hβ₁ : β ≤ 1) (hm : 2 * m ≤ ρ) (hm₁ : m ≤ 1) :
    IsUnitFunctionAt q β r x (fun p ↦ H (f p)) (2 * C * m) := by
  have hm₀ := hf.nonneg
  have b₁ {p : Site n} (hp : d1 x p ≤ r) : ‖f p‖ ≤ ρ := (hf.norm_le p hp).trans (by linarith)
  have b₂ {p : Site n} (hp : d1 x p ≤ r) (ν : Fin 4) : ‖f (p + unit _ ν)‖ ≤ ρ :=
    (hf.norm_add_unit_le hq₁ hp ν).trans hm
  have hx : d1 x x ≤ r := by simp [Transports.d1_self]
  have hCm : 0 ≤ C * m := by positivity
  refine ⟨fun p hp ↦ ?_, fun p hp ν ↦ ?_, fun z hz ν ↦ ?_⟩
  · refine (hH.norm_le (b₁ hp)).trans ?_
    have := mul_le_mul_of_nonneg_left (hf.norm_le p hp) hC
    linarith
  · refine (hH.lipschitz _ _ (b₂ hp ν) (b₁ hp)).trans ?_
    have := mul_le_mul_of_nonneg_left (hf.diff_le p hp ν) hC
    have : 0 ≤ q * (C * m) := by positivity
    linarith
  · refine (hH.second_diff_le _ _ _ _ (b₁ hz) (b₂ hz ν) (b₁ hx) (b₂ hx ν)).trans ?_
    have hρ := unitDistance_le_rpow hq hqr hβ₁ hz
    set s := (q * (d1 x z : ℝ)) ^ β
    have hs : 0 ≤ s := by positivity
    have h₁ := hf.diff_sub_le z hz ν
    have h₂ : ‖f z - f x‖ * ‖f (z + unit _ ν) - f z‖ ≤ s * 1 * (q * m) :=
      mul_le_mul ((hf.norm_sub_le hz).trans (mul_le_mul hρ hm₁ hm₀ hs)) (hf.diff_le z hz ν)
        (norm_nonneg _) (by positivity)
    calc _ ≤ C * (q * m * s + s * 1 * (q * m)) :=
          mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC
      _ = _ := by ring

omit [NeZero n] in
/-- Two functions as one with values in the product. -/
theorem prodMk {g : Site n → F} (hf : IsUnitFunctionAt q β r x f m)
    (hg : IsUnitFunctionAt q β r x g m) : IsUnitFunctionAt q β r x (fun p ↦ (f p, g p)) m where
  norm_le p hp := max_le (hf.norm_le p hp) (hg.norm_le p hp)
  diff_le p hp ν := max_le (hf.diff_le p hp ν) (hg.diff_le p hp ν)
  diff_sub_le z hz ν := max_le (hf.diff_sub_le z hz ν) (hg.diff_sub_le z hz ν)

omit [NeZero n] in
/-- The sum of two functions. -/
theorem add {g : Site n → E} (hf : IsUnitFunctionAt q β r x f m)
    (hg : IsUnitFunctionAt q β r x g m') :
    IsUnitFunctionAt q β r x (fun p ↦ f p + g p) (m + m') where
  norm_le p hp := (norm_add_le _ _).trans (add_le_add (hf.norm_le p hp) (hg.norm_le p hp))
  diff_le p hp ν := by
    rw [add_sub_add_comm, mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hf.diff_le p hp ν) (hg.diff_le p hp ν))
  diff_sub_le z hz ν := by
    rw [add_sub_add_comm, add_sub_add_comm, add_sub_add_comm, mul_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf.diff_sub_le z hz ν) (hg.diff_sub_le z hz ν))

/-- **The product with a scalar function of size one** (Core, the proof of `prop:third-pair`(iii):
the product of `λ` with `χ_♯`). -/
theorem smul [NormedSpace ℂ E] {φ : Site n → ℂ} (hφ : IsUnitFunctionAt q β r x φ 1)
    (hf : IsUnitFunctionAt q β r x f m) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hqr : q * r ≤ 1)
    (hβ₁ : β ≤ 1) : IsUnitFunctionAt q β r x (fun p ↦ φ p • f p) (6 * m) := by
  have hm₀ := hf.nonneg
  have e (p : Site n) (ν : Fin 4) : φ (p + unit _ ν) • f (p + unit _ ν) - φ p • f p =
      φ (p + unit _ ν) • (f (p + unit _ ν) - f p) + (φ (p + unit _ ν) - φ p) • f p := by
    rw [smul_sub, sub_smul]; abel
  refine ⟨fun p hp ↦ ?_, fun p hp ν ↦ ?_, fun z hz ν ↦ ?_⟩
  · rw [norm_smul]
    have := mul_le_mul (hφ.norm_le p hp) (hf.norm_le p hp) (norm_nonneg _) zero_le_one
    linarith
  · rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h₁ := mul_le_mul (hφ.norm_add_unit_le hq₁ hp ν) (hf.diff_le p hp ν) (norm_nonneg _)
      (by norm_num)
    have h₂ := mul_le_mul (hφ.diff_le p hp ν) (hf.norm_le p hp) (norm_nonneg _) (by positivity)
    have : 0 ≤ q * m := by positivity
    linarith
  · have hx : d1 x x ≤ r := by simp [Transports.d1_self]
    have hρ := unitDistance_le_rpow hq hqr hβ₁ hz
    set s := (q * (d1 x z : ℝ)) ^ β
    have hs : 0 ≤ s := by positivity
    have a₁ : ‖φ (z + unit _ ν) - φ (x + unit _ ν)‖ ≤ 2 * s := by
      have h₁ := hφ.norm_sub_le hz
      have h₂ := hφ.diff_sub_le z hz ν
      have h₃ : φ (z + unit _ ν) - φ (x + unit _ ν) = (φ z - φ x) +
          ((φ (z + unit _ ν) - φ z) - (φ (x + unit _ ν) - φ x)) := by abel
      rw [h₃]
      refine (norm_add_le _ _).trans ?_
      have := mul_le_mul_of_nonneg_right hq₁ hs
      linarith
    have a₂ : ‖f z - f x‖ ≤ s * m := (hf.norm_sub_le hz).trans (mul_le_mul_of_nonneg_right hρ hm₀)
    have key : (φ (z + unit _ ν) • f (z + unit _ ν) - φ z • f z) -
        (φ (x + unit _ ν) • f (x + unit _ ν) - φ x • f x) =
        φ (z + unit _ ν) • ((f (z + unit _ ν) - f z) - (f (x + unit _ ν) - f x)) +
        (φ (z + unit _ ν) - φ (x + unit _ ν)) • (f (x + unit _ ν) - f x) +
        (((φ (z + unit _ ν) - φ z) - (φ (x + unit _ ν) - φ x)) • f z +
          (φ (x + unit _ ν) - φ x) • (f z - f x)) := by
      simp only [smul_sub, sub_smul]; abel
    rw [key]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_smul]
    have h₁ := mul_le_mul (hφ.norm_add_unit_le hq₁ hz ν) (hf.diff_sub_le z hz ν) (norm_nonneg _)
      (by norm_num)
    have h₂ := mul_le_mul a₁ (hf.diff_le x hx ν) (norm_nonneg _) (by positivity)
    have h₃ := mul_le_mul (hφ.diff_sub_le z hz ν) (hf.norm_le z hz) (norm_nonneg _) (by positivity)
    have h₄ := mul_le_mul (hφ.diff_le x hx ν) a₂ (norm_nonneg _) (by positivity)
    linarith

end IsUnitFunctionAt

end CoreLean.WilsonLoop

end
