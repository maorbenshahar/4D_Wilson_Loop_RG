module

public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.GaugeGroup.RepresentationExtension
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm

/-!
# Complexified covariance

[WL] `lem:complexified-covariance`: let `F` be a holomorphic function of the pairs `q = (𝐔, 𝐉)` on
the bonds of `X`, with values in the linear maps of the space of a representation `π` of `G`, on a
set `𝒟` invariant under the gauge transformations with values in `G`, and let
`F(q^v) = π(v(x)) F(q) π(v(x'))⁻¹` for these.  Then the same law holds for a gauge transformation
`u_1` with values in `G^c` which a continuous path `u_t`, with `u_0 = 1` and `q^{u_t} ∈ 𝒟`, joins to
the identity.  At complex elements `π` is read through its holomorphic extension to `G^c`
(`UnitaryRep.complexified`).

## Main statements

* `CoreLean.GaugeGroup.eventually_exists_expU_eq`: the elements of `G^c` near `1` are the
  exponentials of the small elements of `𝔤^c`.
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.exists_covariant_near`: the law for the small complex
  gauge transformations `e^{iλ}`.
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.covariant_of_path`: **`lem:complexified-covariance`**.
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.eq_of_path_of_eq_one`: the form
  `eq:base-point-invariance`, for `x = x'` and `u_1(x) = 1`.

## Implementation notes

* [WL] applies the identity theorem on a component of an open subset of `(G^c)^S`.  Here the law is
  proved near the identity at every pair of `𝒟`, from the points of `𝔤^S` (upstream's
  `RealPoints.real_points_near`), and `t ↦ π(u_t(x))⁻¹ F(q^{u_t}) π(u_t(x'))` is then locally
  constant, `π` being a homomorphism on `G^c`.  This is the route of upstream's
  `RetainedUnit.gauge_path`, which treats invariant scalar functions of the pairs of a sequence of
  lattices.
* [WL] takes `𝒟` open.  `PairOn.HolomorphicOn` asks for a holomorphic extension of `F` to an open
  subset of the manifold of the pairs which contains `𝒟`, so that this is not needed.
* The conditions on the path are asked at the sites of `X` only.

## References

* [WL] `lem:complexified-covariance`, `eq:complexified-covariance`, `eq:base-point-invariance`.
* Core, the proof of `thm:fluctuation-integral`, "Complex gauge transformations".
-/

@[expose] public section

open Set Filter Topology Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-! ### The elements of `G^c` near the identity -/

/-- **The elements of `G^c` near `1` are the exponentials of the small elements of `𝔤^c`** (Core
`def:group`(i), `lem:logarithm`). -/
theorem GaugeGroup.eventually_exists_expU_eq {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier]
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : Matrix (Fin N) (Fin N) ℂ in 𝓝 1, ∀ V ∈ G.complexified, (V : Matrix _ _ ℂ) = W →
      ∃ Y ∈ G.lieC, ‖Y‖ < δ ∧ V = expU (I • Y) := by
  have hsmall : ∀ᶠ W : Matrix (Fin N) (Fin N) ℂ in 𝓝 1, ‖W - 1‖ < min (1 / 2) (δ / 2) :=
    mem_of_superset (Metric.ball_mem_nhds 1 (by positivity)) fun _ ↦ mem_ball_iff_norm.1
  filter_upwards [G.eventually_logM_mem_lieC_of_mem_complexified, hsmall] with W hlog hW V hV hVW
  have h1 : ‖W - 1‖ < 1 / 2 := hW.trans_le (min_le_left _ _)
  refine ⟨-I • LogM W, (G.lieCSubmodule G.lieInput_of_compactSpace).smul_mem _ (hlog V hV hVW),
    ?_, Units.ext ?_⟩
  · rw [norm_smul, norm_neg, norm_I, one_mul]
    linarith [RegularAverages.norm_LogM_le h1.le, hW.trans_le (min_le_right _ _)]
  · rw [expU_val, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, exp_LogM (by linarith), hVW]

namespace WilsonLoop.PairOn

variable {N n d : ℕ} [NeZero n] {G : GaugeGroup N} {X : Finset (Site n)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The transform of a pair by `e^{iλ}` is an entire function of `λ`. -/
theorem analyticAt_toAmbient_gauge_expU (q : PairOn N X) (l : Site n → Mat) :
    AnalyticAt ℂ (fun l : Site n → Mat ↦ (q.gauge fun y ↦ expU (I • l y)).toAmbient) l := by
  have h1 (y : Site n) : AnalyticAt ℂ (fun l : Site n → Mat ↦ I • l y) l :=
    (I • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) y).analyticAt l
  have hexp (y : Site n) :
      AnalyticAt ℂ (fun l : Site n → Mat ↦ ((expU (I • l y) : GLN) : Mat)) l :=
    (NormedSpace.exp_analytic _).comp (h1 y)
  have hinv (y : Site n) :
      AnalyticAt ℂ (fun l : Site n → Mat ↦ (((expU (I • l y))⁻¹ : GLN) : Mat)) l := by
    simp only [expU_inv]
    exact (NormedSpace.exp_analytic _).comp (h1 y).neg
  exact (AnalyticAt.pi fun b ↦ ((hexp _).mul analyticAt_const).mul (hinv _)).prod
    (AnalyticAt.pi fun b ↦ ((hexp _).mul analyticAt_const).mul (hinv _))

variable [CompactSpace G.carrier] {D : Set (PairOn N X)}
  {F : PairOn N X → Matrix (Fin d) (Fin d) ℂ} {π : UnitaryRep G d} {x x' : Site n}

/-- **The covariance law near the identity**: at a pair `p` of `𝒟`, for the complex gauge
transformations `e^{iλ}` with small `λ` with values in `𝔤^c`. -/
theorem HolomorphicOn.exists_covariant_near (hF : HolomorphicOn G D F)
    (hDc : ∀ p ∈ D, p.MemComplexified G)
    (hD : ∀ p ∈ D, ∀ v : Site n → G.carrier, p.gauge (fun y ↦ v y) ∈ D)
    (hcov : ∀ p ∈ D, ∀ v : Site n → G.carrier, F (p.gauge fun y ↦ v y) =
      (π (v x) : Matrix (Fin d) (Fin d) ℂ) * F p * (π (v x')⁻¹ : Matrix (Fin d) (Fin d) ℂ))
    {p : PairOn N X} (hp : p ∈ D) :
    ∃ δ > 0, ∀ l : Site n → Mat, (∀ y, l y ∈ G.lieC) → ‖l‖ < δ →
      (p.gauge fun y ↦ expU (I • l y)) ∈ D →
        F (p.gauge fun y ↦ expU (I • l y)) =
          π.complexExp G.lieInput_of_compactSpace (l x) * F p *
            π.complexExp G.lieInput_of_compactSpace (-l x') := by
  set hG := G.lieInput_of_compactSpace
  obtain ⟨O, hO, hDO, g, hg, hloc⟩ := hF
  obtain ⟨V, hV, H, hH, hgH⟩ := hloc p (hDc p hp) (hDO (mem_image_of_mem _ hp))
  -- the transform `Φ(λ)` of `p` by `e^{iλ}`, in the ambient coordinates
  set Φ : (Site n → Mat) → Ambient N X := fun l ↦ (p.gauge fun y ↦ expU (I • l y)).toAmbient
  have hΦ (l) : AnalyticAt ℂ Φ l := analyticAt_toAmbient_gauge_expU p l
  have hΦ0 : Φ 0 = p.toAmbient := by
    have : (fun y : Site n ↦ expU (I • (0 : Site n → Mat) y)) = (1 : Site n → GLN) :=
      funext fun y ↦ Units.ext (by simp)
    simp only [Φ, this, gauge_one]
  set W : Set (Site n → Mat) := Φ ⁻¹' (interior V ∩ O)
  have hW : IsOpen W := (isOpen_interior.inter hO).preimage
    (continuous_iff_continuousAt.2 fun l ↦ (hΦ l).continuousAt)
  have hW0 : (0 : Site n → Mat) ∈ W := by
    rw [mem_preimage, hΦ0]
    exact ⟨mem_interior_iff_mem_nhds.2 hV, hDO (mem_image_of_mem _ hp)⟩
  -- the values of `F` at the transforms which belong to `𝒟`
  have hval {l : Site n → Mat} (hl : l ∈ W) (hlD : (p.gauge fun y ↦ expU (I • l y)) ∈ D) :
      F (p.gauge fun y ↦ expU (I • l y)) = H (Φ l) :=
    (hg hlD).symm.trans (hgH _ (hDc _ hlD) (interior_subset hl.1) hl.2)
  have hproj (y : Site n) : Differentiable ℂ fun l : Site n → Mat ↦ l y := fun l ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) y).analyticAt
      l).differentiableAt
  have hK : DifferentiableOn ℂ (fun l : Site n → Mat ↦
      H (Φ l) - π.complexExp hG (l x) * F p * π.complexExp hG (-l x')) W := by
    refine DifferentiableOn.sub (fun l hl ↦ ?_) (Differentiable.differentiableOn ?_)
    · exact ((hH.differentiableAt (mem_interior_iff_mem_nhds.1 hl.1)).comp l
        (hΦ l).differentiableAt).differentiableWithinAt
    · exact (((π.differentiable_complexExp hG).comp (hproj x)).mul_const _).mul
        ((π.differentiable_complexExp hG).comp (hproj x').neg)
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW 0 hW0
  obtain ⟨δ, hδ, h⟩ := RealPoints.real_points_near G G.isClosed_mats hW hK hW0
    (fun _ ↦ G.zero_mem_lie) hr fun l hl hlr ↦ by
      have hlD := hD p hp fun y ↦ ⟨expU (I • l y), GaugeGroup.expU_I_smul_mem (hl y)⟩
      have hlW : l ∈ W := hrW (by rwa [Metric.mem_ball, dist_eq_norm])
      have e : (⟨expU (I • l x'), GaugeGroup.expU_I_smul_mem (hl x')⟩ : G.carrier)⁻¹ =
          ⟨expU (I • -l x'), GaugeGroup.expU_I_smul_mem (G.neg_mem_lie (hl x'))⟩ :=
        Subtype.ext (by simp [expU_inv])
      have h := hcov p hp fun y ↦ ⟨expU (I • l y), GaugeGroup.expU_I_smul_mem (hl y)⟩
      rw [e, ← π.complexExp_of_mem_lie hG (hl x),
        ← π.complexExp_of_mem_lie hG (G.neg_mem_lie (hl x'))] at h
      rw [sub_eq_zero, ← hval hlW hlD, h]
  refine ⟨min δ r, lt_min hδ hr, fun l hl hln hlD ↦ ?_⟩
  have hlW : l ∈ W := hrW (by
    rw [Metric.mem_ball, dist_zero_right]
    exact hln.trans_le (min_le_right _ _))
  rw [hval hlW hlD]
  exact sub_eq_zero.1 (h l hl (by rw [sub_zero]; exact hln.trans_le (min_le_left _ _)))

/-- **Complexified covariance** ([WL] `lem:complexified-covariance`): let `F` be holomorphic on a
set `𝒟` of pairs with values in `G^c` and `𝔤^c` which is invariant under the gauge transformations
`v` with values in `G`, with `F(q^v) = π(v(x)) F(q) π(v(x'))⁻¹`.  If `u_t`, `t ∈ [0, 1]`, is a
continuous path of gauge transformations with values in `G^c`, `u_0 = 1` and `q^{u_t} ∈ 𝒟`, then
`F(q^{u_1}) = π(u_1(x)) F(q) π(u_1(x'))⁻¹`. -/
theorem HolomorphicOn.covariant_of_path (hF : HolomorphicOn G D F)
    (hDc : ∀ p ∈ D, p.MemComplexified G)
    (hD : ∀ p ∈ D, ∀ v : Site n → G.carrier, p.gauge (fun y ↦ v y) ∈ D)
    (hcov : ∀ p ∈ D, ∀ v : Site n → G.carrier, F (p.gauge fun y ↦ v y) =
      (π (v x) : Matrix (Fin d) (Fin d) ℂ) * F p * (π (v x')⁻¹ : Matrix (Fin d) (Fin d) ℂ))
    (hx : x ∈ X) (hx' : x' ∈ X) {q : PairOn N X} {u : ℝ → Site n → GLN}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ X, u t y ∈ G.complexified)
    (huc : ∀ y ∈ X, ContinuousOn (fun t ↦ (u t y : Mat)) (Icc 0 1)) (hu0 : ∀ y ∈ X, u 0 y = 1)
    (huD : ∀ t ∈ Icc (0 : ℝ) 1, q.gauge (u t) ∈ D) :
    F (q.gauge (u 1)) = π.complexified ⟨u 1 x, hu 1 (right_mem_Icc.2 zero_le_one) x hx⟩ * F q *
      π.complexified ⟨u 1 x', hu 1 (right_mem_Icc.2 zero_le_one) x' hx'⟩⁻¹ := by
  classical
  -- `c(t) = π(u_t(x))⁻¹ F(q^{u_t}) π(u_t(x'))` is locally constant
  let g (y : Site n) (hy : y ∈ X) (t : Icc (0 : ℝ) 1) : G.complexified := ⟨u t y, hu t t.2 y hy⟩
  let c (t : Icc (0 : ℝ) 1) : Matrix (Fin d) (Fin d) ℂ :=
    π.complexified (g x hx t)⁻¹ * F (q.gauge (u t)) * π.complexified (g x' hx' t)
  have hc : IsLocallyConstant c := by
    refine IsLocallyConstant.iff_eventually_eq c |>.2 fun t ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hF.exists_covariant_near hDc hD hcov (huD t t.2)
    have hchart (y : Site n) (hy : y ∈ X) : ∀ᶠ s : Icc (0 : ℝ) 1 in 𝓝 t,
        ∃ Y ∈ G.lieC, ‖Y‖ < δ ∧ u s y * (u t y)⁻¹ = expU (I • Y) := by
      have h1 : Tendsto (fun s : Icc (0 : ℝ) 1 ↦ (u s y : Mat) * ((u t y)⁻¹ : GLN))
          (𝓝 t) (𝓝 1) := by
        rw [← Units.mul_inv (u t y)]
        exact ((continuousOn_iff_continuous_domRestrict.1 (huc y hy)).tendsto t).mul_const _
      filter_upwards [h1.eventually (G.eventually_exists_expU_eq hδ)] with s hs
      exact hs _ (G.complexified.mul_mem (hu s s.2 y hy) (G.complexified.inv_mem (hu t t.2 y hy)))
        rfl
    filter_upwards [(eventually_all_finset X).2 hchart] with s hs
    choose! Y hY hYn hYe using hs
    -- `u_s = e^{iλ} u_t` on `X`, `λ = Y` on `X` and `0` elsewhere
    let l : Site n → Mat := fun y ↦ if y ∈ X then Y y else 0
    have hl (y : Site n) (hy : y ∈ X) : l y = Y y := ite_eq_left hy
    have hus : q.gauge (u s) = (q.gauge (u t)).gauge fun y ↦ expU (I • l y) := by
      rw [gauge_gauge]
      exact gauge_congr (fun y hy ↦ by rw [Pi.mul_apply, hl y hy, ← hYe y hy,
        inv_mul_cancel_right]) q
    have hlC (y : Site n) : l y ∈ G.lieC := by
      by_cases hy : y ∈ X
      · exact hl y hy ▸ hY y hy
      · simpa [l, hy] using GaugeGroup.lie_subset_lieC G.zero_mem_lie
    have hln : ‖l‖ < δ := (pi_norm_lt_iff hδ).2 fun y ↦ by
      by_cases hy : y ∈ X
      · exact hl y hy ▸ hYn y hy
      · simpa [l, hy] using hδ
    have hmem (y : Site n) : expU (I • l y) ∈ G.complexified :=
      Subgroup.subset_closure ⟨_, hlC y, rfl⟩
    have hg (y : Site n) (hy : y ∈ X) : g y hy s = ⟨expU (I • l y), hmem y⟩ * g y hy t :=
      Subtype.ext (by simp [g, hl y hy, ← hYe y hy])
    have hexp (y : Site n) := π.complexified_expU G.lieInput_of_compactSpace (hlC y) (hmem y)
    have hneg (y : Site n) : π.complexExp G.lieInput_of_compactSpace (-l y) *
        π.complexExp G.lieInput_of_compactSpace (l y) = 1 := π.complexExp_neg_mul _ _
    have hinv : π.complexified (⟨expU (I • l x), hmem x⟩ : G.complexified)⁻¹ *
        π.complexExp G.lieInput_of_compactSpace (l x) = 1 := by
      rw [← hexp, ← map_mul, inv_mul_cancel, map_one]
    have hF' := h l hlC hln (hus ▸ huD s s.2)
    simp only [c, hg, _root_.mul_inv_rev, map_mul, hexp, hus, hF']
    calc _ = π.complexified (g x hx t)⁻¹ *
          (π.complexified (⟨expU (I • l x), hmem x⟩ : G.complexified)⁻¹ *
            π.complexExp G.lieInput_of_compactSpace (l x)) * F (q.gauge (u t)) *
          (π.complexExp G.lieInput_of_compactSpace (-l x') *
            π.complexExp G.lieInput_of_compactSpace (l x')) * π.complexified (g x' hx' t) := by
          simp only [mul_assoc]
      _ = _ := by rw [hinv, hneg, mul_one, mul_one]
  have h01 := hc.apply_eq_of_preconnectedSpace 1 0
  -- `c(0) = F(q)`
  have h0 : c 0 = F q := by
    have e (y : Site n) (hy : y ∈ X) : g y hy 0 = 1 := Subtype.ext (hu0 y hy)
    have eq0 : q.gauge (u 0) = q := (gauge_congr (u' := 1) hu0 q).trans (gauge_one q)
    simp only [c, e, inv_one, map_one, one_mul, mul_one]
    exact congrArg F eq0
  change _ = π.complexified (g x hx 1) * F q * π.complexified (g x' hx' 1)⁻¹
  have hone (y : Site n) (hy : y ∈ X) :
      π.complexified (g y hy 1) * π.complexified (g y hy 1)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [← h0, ← h01]
  calc F (q.gauge (u 1)) = (π.complexified (g x hx 1) * π.complexified (g x hx 1)⁻¹) *
        F (q.gauge (u 1)) * (π.complexified (g x' hx' 1) * π.complexified (g x' hx' 1)⁻¹) := by
        rw [hone x hx, hone x' hx', one_mul, mul_one]
    _ = _ := by simp only [c, mul_assoc]; rfl

/-- **Invariance under the complex gauge transformations which fix the base point** ([WL]
`eq:base-point-invariance`): `F(q^{u_1}) = F(q)` for a function `F` which transforms by
`F(q^v) = π(v(x)) F(q) π(v(x))⁻¹` and a path `u_t` as in `HolomorphicOn.covariant_of_path` with
`u_1(x) = 1`. -/
theorem HolomorphicOn.eq_of_path_of_eq_one (hF : HolomorphicOn G D F)
    (hDc : ∀ p ∈ D, p.MemComplexified G)
    (hD : ∀ p ∈ D, ∀ v : Site n → G.carrier, p.gauge (fun y ↦ v y) ∈ D)
    (hcov : ∀ p ∈ D, ∀ v : Site n → G.carrier, F (p.gauge fun y ↦ v y) =
      (π (v x) : Matrix (Fin d) (Fin d) ℂ) * F p * (π (v x)⁻¹ : Matrix (Fin d) (Fin d) ℂ))
    (hx : x ∈ X) {q : PairOn N X} {u : ℝ → Site n → GLN}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ X, u t y ∈ G.complexified)
    (huc : ∀ y ∈ X, ContinuousOn (fun t ↦ (u t y : Mat)) (Icc 0 1)) (hu0 : ∀ y ∈ X, u 0 y = 1)
    (huD : ∀ t ∈ Icc (0 : ℝ) 1, q.gauge (u t) ∈ D) (hux : u 1 x = 1) :
    F (q.gauge (u 1)) = F q := by
  have e : (⟨u 1 x, hu 1 (right_mem_Icc.2 zero_le_one) x hx⟩ : G.complexified) = 1 :=
    Subtype.ext hux
  rw [hF.covariant_of_path hDc hD hcov hx hx hu huc hu0 huD, e, inv_one, map_one, one_mul, mul_one]

end WilsonLoop.PairOn

end CoreLean
