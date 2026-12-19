import CoreLean.WilsonLoop.Core.UnitAverageFixedPoint

/-!
# The fixed point `D̃` of `lem:unit-average-bond`(iii) has a holomorphic germ at each point

The fixed point `D̃(B)(c)` of the map `Φ_c` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:unit-average-bond`(iii); `unitD`) is defined at every configuration and form, as the unique
fixed point of `Φ_c` in the ball of radius `a_7`, and is holomorphic on open sets of
configurations on which the hypothesis of the lemma holds (`analyticOnNhd_unitD_apply_comp`).
Along a family `(V(p), B(p))` of configurations and forms, at a point `p₀` where the hypothesis
holds and `‖B(p₀)‖_c < a_7`, it has a holomorphic germ: the analytic implicit function theorem at
the single point `p₀` gives an analytic family `g` of fixed points of `Φ_c` through `D̃(B(p₀))(c)`
(`AnalyticAt.exists_analyticAt_isFixedPt_of_norm_fderiv_lt_one`), since `Φ_c` is analytic there
with `‖∂_z Φ_c‖ ≤ 1/2` at its fixed point, inside the ball; and by the uniqueness of the fixed
point, `D̃(B(p))(c) = g(p)` at every `p` near `p₀` at which the hypothesis holds.  No hypothesis is
asked at the points near `p₀`: along a real family of gauge fields inside a complex space of
configurations, it holds at the real points only.

## Main statements

* `CoreLean.WilsonLoop.exists_analyticAt_unitD_apply_eq`: the germ of `D̃(·)(c)` at `p₀`.
* `CoreLean.WilsonLoop.analyticAt_unitD_apply_comp`: `D̃(B(p))(c)` is analytic at a point near
  which the hypothesis holds.

## References

* Core `lem:unit-average-bond`(iii), `prop:unit-linearising`(ii).
-/

open Filter Metric Function
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {c : Fin 4 × Site m} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : E → Config N (L * m)} {B : E → Form1 N (L * m)} {p₀ : E}

/-- **`D̃` has a holomorphic germ at each point where the hypothesis of `lem:unit-average-bond`
holds** (derived; not stated in the Core; from `lem:unit-average-bond`(iii)): along families
`V(p)`, `B(p)` analytic at `p₀`, where the hypothesis of the lemma holds for `V(p₀)` and
`‖B(p₀)‖_c < a_7`, there is a function `g` analytic at `p₀` with `D̃(B(p))(c) = g(p)`, formed with
`V(p)`, at every `p` near `p₀` at which the hypothesis holds for `V(p)`.  The function `g` is the
analytic family of fixed points of `Φ_c` through `D̃(B(p₀))(c)` given by the analytic implicit
function theorem (`AnalyticAt.exists_analyticAt_isFixedPt_of_norm_fderiv_lt_one`): `Φ_c` is
analytic at the fixed point (`analyticAt_unitFixedMap_comp`), a contraction with the constant `1/2`
on the ball of radius `a_7` (`lipschitzOnWith_unitFixedMap`) whose fixed point lies inside the ball
(`norm_unitD_apply_lt`); near `p₀`, `g(p)` is a fixed point inside the ball, hence `D̃(B(p))(c)`
where the hypothesis holds (`unitD_apply_eq_of_le`). -/
theorem exists_analyticAt_unitD_apply_eq (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (hB : AnalyticAt ℂ B p₀)
    {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N (L * m)}
    (h : IsNearTrivialWith L G (V p₀) c (unitNearRadius r L) u A)
    (hB₀ : blockNorm L c (B p₀) < unitFixedRadius r L) :
    ∃ g : E → Matrix (Fin N) (Fin N) ℂ, AnalyticAt ℂ g p₀ ∧ ∀ᶠ p in 𝓝 p₀,
      (∃ (u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N (L * m)),
        IsNearTrivialWith L G (V p) c (unitNearRadius r L) u A) →
      unitD r L (V p) (B p) c.1 c.2 = g p := by
  have hspec := unitD_apply_spec_of_le hr hL hm h hB₀.le
  have hlt := norm_unitD_apply_lt hr hL hm h hB₀.le
  generalize unitD r L (V p₀) (B p₀) c.1 c.2 = z₀ at hspec hlt
  -- `Φ_c` is analytic at `(p₀, z₀)`
  have hV' : ∀ σ w, AnalyticAt ℂ (fun q : E × Matrix (Fin N) (Fin N) ℂ ↦
      ((V q.1 σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (p₀, z₀) :=
    fun σ w ↦ (hV σ w).comp_of_eq analyticAt_fst rfl
  have hB' : AnalyticAt ℂ (fun q : E × Matrix (Fin N) (Fin N) ℂ ↦ B q.1) (p₀, z₀) :=
    hB.comp_of_eq analyticAt_fst rfl
  have hΦ : AnalyticAt ℂ (fun q : E × Matrix (Fin N) (Fin N) ℂ ↦
      unitFixedMap r L (V q.1) c (B q.1) q.2) (p₀, z₀) :=
    analyticAt_unitFixedMap_comp hr hL hm hV' hB' analyticAt_snd h hB₀.le hspec.1
  -- `‖∂_z Φ_c(p₀, z₀)‖ ≤ 1/2`, `z₀` being inside the ball on which `Φ_c` contracts
  have hd : ‖fderiv ℂ (fun z ↦ unitFixedMap r L (V p₀) c (B p₀) z) z₀‖ < 1 := by
    have hD : HasFDerivAt (fun z ↦ unitFixedMap r L (V p₀) c (B p₀) z)
        (fderiv ℂ (fun z ↦ unitFixedMap r L (V p₀) c (B p₀) z) z₀) z₀ :=
      hΦ.curry_right.differentiableAt.hasFDerivAt
    refine (hD.le_of_lipschitzOn (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hlt))
      (lipschitzOnWith_unitFixedMap hr hL hm h hB₀.le)).trans_lt ?_
    norm_num
  obtain ⟨g, hg, hg₀, hfix⟩ :=
    hΦ.exists_analyticAt_isFixedPt_of_norm_fderiv_lt_one hspec.2.symm hd
  refine ⟨g, hg, ?_⟩
  have hg0 : ‖g p₀‖ < unitFixedRadius r L := by
    rw [hg₀]
    exact hlt
  have hgn : ∀ᶠ p in 𝓝 p₀, ‖g p‖ < unitFixedRadius r L :=
    hg.continuousAt.norm.eventually (gt_mem_nhds hg0)
  have hBn : ∀ᶠ p in 𝓝 p₀, blockNorm L c (B p) < unitFixedRadius r L :=
    hB.continuousAt.preimage_mem_nhds ((isOpen_setOf_blockNorm_lt c _).mem_nhds hB₀)
  filter_upwards [hgn, hBn, hfix] with p hgp hBp hfp ⟨u', A', h'⟩
  exact unitD_apply_eq_of_le hr hL hm h' hBp.le hgp.le hfp.eq.symm

/-- **`D̃` is analytic at a point near which the hypothesis of `lem:unit-average-bond` holds**
(Core, `lem:unit-average-bond`(iii)): along families `V(p)`, `B(p)` analytic at `p₀`, such that
the hypothesis of the lemma holds for `V(p)` at every `p` near `p₀` and `‖B(p₀)‖_c < a_7`, the map
`p ↦ D̃(B(p))(c)` formed with `V(p)` is analytic at `p₀` (`exists_analyticAt_unitD_apply_eq`). -/
theorem analyticAt_unitD_apply_comp (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (hB : AnalyticAt ℂ B p₀)
    (hN : ∀ᶠ p in 𝓝 p₀, ∃ (u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (A : Form1 N (L * m)), IsNearTrivialWith L G (V p) c (unitNearRadius r L) u A)
    (hB₀ : blockNorm L c (B p₀) < unitFixedRadius r L) :
    AnalyticAt ℂ (fun p ↦ unitD r L (V p) (B p) c.1 c.2) p₀ := by
  obtain ⟨u, A, h⟩ := hN.self_of_nhds
  obtain ⟨g, hg, heq⟩ := exists_analyticAt_unitD_apply_eq hr hL hm hV hB h hB₀
  exact hg.congr (by filter_upwards [hN, heq] with p hp hpe using (hpe hp).symm)

end CoreLean.WilsonLoop
