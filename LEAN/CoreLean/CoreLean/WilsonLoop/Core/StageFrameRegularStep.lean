module

public import CoreLean.WilsonLoop.Core.StageFrameRegularForms

/-!
# Smallness on the whole domain of a stage

## Main statements

`StageBondBounds.step` propagates the bounds of the repaired link
and the choice of gauge inside the common hole.

## References

Core `lem:stage-frame` (a),(c),(d), `lem:chain-link`, `eq:link-smallness`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks IsSmallOld LocalisedSetting StageFrameData

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {m : ℕ} {ν : FlowNumbers} {U : GField G C.size}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}
  {D T : StageFrameData G C.toScales E} {p : E} {c : E → Config N C.size}
  {Cl Cfl cg ϑf ϑ s t b δ : ℝ} {Cβ : ℝ → ℝ}
  {θ : Site C.size → ℝ} {f : Form1 N C.size}
  {z : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "Mc" => C.L ^ (CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "R₊" => Rₘ (m + 1)
local notation "k" => StageFrameData.gauge T (R₊) p
local notation "err" => b * Real.exp (-(δ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ))
local notation "out" => b * Real.exp (-(δ / 4) * (C.M * C.R n : ℝ))

/-- The step of `lem:stage-frame` on fine bonds. On both strips the
adjoint change of frame costs at most two. In the hole use the continued
gauge, updating it by the relative transformation for the next step. -/
theorem StageBondBounds.step (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (H : h𝒳.StageBondBounds hX hL 𝔫 (m + 1) T p D.τ)
    (h : T.Ready (R₊) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ (m + 1)) Q Qℝ Cl Cfl cg Cβ c)
    (hp : p ∈ Q)
    (hres : (R₊).HasStageRestriction n (Yₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
      ϑf ϑ (T.a + T.b) U (T.argument p) (c p) (T.transform p))
    (ht : ϑ ≤ 1 / 16) (hd : 2 * (|cg| * stageFlowSize Cl (T.a + T.b)) + T.γ ≤ 1 / 16)
    (hχ : (R₊).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n (Yₘ (m + 1)) T.maps.cutoff)
    (hs : 0 ≤ s) (hτ : D.τ ≤ 1 / 2048) (hstep : (1 + s) * T.τ + s ≤ D.τ)
    (hpay : 192 * (Real.exp (ν.rate * (4 * C.L)) * stageFlowSize Cl (T.a + T.b)) ≤ s)
    (hin : ∀ x ∈ (R₊).Y, unitNorm U.toConfig (D.base p).form ((R₊).D.spacingAt x) x ≤ D.τ)
    (hout : ∀ d ∈ bondsIn (Rₘ m).X, d.2 ∉ (R₊).Y →
      (D.base p).form d.1 d.2 = movedForm (C.spacing 0) (T.field p) (T.base p).form d.1 d.2)
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (hb : 0 ≤ b) (hcost : 6 * err + 3 * out ≤ D.a + D.b) (he : err ≤ t)
    (hf : ∀ y ∈ siteNbhd (Yₘ m) (6 * Mc * C.L ^ n), ∀ l,
      StageStrip ℓ P.toOperationParams X m y l →
      unitNorm (c p) f (((h𝒳 X hX).stageLocalSeq hL 𝔫 m).spacingAt y) y +
        ChainFar.gaugeError (z y) ≤ b * Real.exp (-(δ / 4) * l))
    (hfields : D.inner p = stageInnerForm θ k f ∧ D.outer p = stageOuterForm k f)
    (hg : ∀ y ∉ (Rₘ m).Y, y ∈ siteNbhd hole 1 → D.gauge (Rₘ m) p y = z y * k y) :
    h𝒳.StageBondBounds hX hL 𝔫 m D p ((1 + t) * D.τ + t) := by
  have hm' : m < P.depth := by unfold OperationParams.oldOrder at hm; omega
  have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm'.le
    (fun he ↦ (hm'.ne he).elim)
  rw [stageFrameParent_of_lt _ _ _ _ _ hm'] at hn
  have hw (x) (hx : x ∈ (Rₘ m).X) (hy : x ∈ siteNbhd hole (8 * Mc * C.L ^ ord)) :=
    mem_stageFrameDomain_of_near_hole (Nat.le_succ_of_le hm'.le) hR hx hy
  have hk (x) (hx : x ∈ (Rₘ m).X) (hy : x ∈ siteNbhd (Yₘ m) (6 * Mc * C.L ^ n)) :
      ∃ v g : GLN, k x = v * g ∧ ‖(v : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier := by
    by_cases ho : x ∈ hole
    · obtain ⟨v, g, hv, hv', hg⟩ := H.gauge x (hn.X_subset_X hx) ho
      exact ⟨v, g, hv, hv'.trans (hτ.trans (by norm_num)), hg⟩
    exact stageCollar_gauge hm h hp hres ht hd hy
      (h𝒳.stageFrameSetting_sdiff_subset 𝔫.toBoundaryParams hL hX (m := m) (by omega)
        (mem_sdiff.2 ⟨hx, ho⟩))
  have hnorm (x) (hx : x ∈ (Rₘ m).X) (hy : x ∈ siteNbhd (Yₘ m) (6 * Mc * C.L ^ n))
      (l) (hl : StageStrip ℓ P.toOperationParams X m x l) (μ : Fin 4) :=
    mul_norm_stageOuterForm_le (C.spacing_monotone (Nat.zero_le _))
      ((le_add_of_nonneg_right ((norm_nonneg _).trans (le_max_left _ _))).trans
        (hf x hy l hl)) (hk x hx hy) μ
  have hhole (x) (hx : x ∈ (Rₘ m).X) (ho : x ∈ siteNbhd hole (8 * Mc * C.L ^ ord)) :=
    stageStrip_hole (h𝒳 := h𝒳) (hX := hX) (𝔟 := 𝔫.toBoundaryParams) (m := m) hL
      (stageFrameDomain_subset (hw x hx ho))
      (siteNbhd_mono Subset.rfl (by gcongr; norm_num) ho)
  have hi : 0 ≤ err := by positivity
  have ho : 0 ≤ out := by positivity
  refine ⟨⟨h.base_le_on_bonds hp hχ H.toBondBounds hs hτ hstep hpay hn.X_subset_X hin hout,
    ?_, ?_⟩, ?_⟩
  · intro d hd
    rw [hfields.1]
    by_cases hmem : d.2 ∈ siteNbhd hole (8 * Mc * C.L ^ ord)
    swap
    · rw [(stageInnerForm_support hθ d.1).2 hmem, norm_zero, mul_zero]
      linarith only [hi, ho, hcost]
    have hx := (mem_bondsIn.1 hd).1
    have hu := hnorm _ hx (subset_siteNbhd _ _ (hw _ hx hmem)) _ (hhole _ hx hmem) d.1
    rw [stageInnerForm, scaleForm_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hθ.mem_Icc d.2).1]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (hθ.mem_Icc d.2).2) (C.spacing_pos 0).le).trans (hu.trans (by linarith only [hi, ho, hcost]))
  · intro d hd
    obtain ⟨hb, hy, hz⟩ := mem_filter.1 hd
    rw [hfields.2]
    exact (hnorm _ (mem_bondsIn.1 hb).1 hy _
      (stageStrip_collar hL 𝔫.toBoundaryParams hm hR hz) d.1).trans
        (by linarith only [hi, ho, hcost])
  intro x hx hmem
  have hw' := subset_siteNbhd _ (8 * Mc * C.L ^ ord) hmem
  have ha := hf x (subset_siteNbhd _ _ (hw x hx hw')) _ (hhole x hx hw')
  have hz := (le_max_left _ _).trans ((le_add_of_nonneg_left
    (unitNorm_nonneg (DomainSeq.spacingAt_pos _ _).le)).trans (ha.trans he))
  obtain ⟨v, g, hv, hv', hg'⟩ := H.gauge x (hn.X_subset_X hx) hmem
  refine ⟨z x * v, g, ?_, ?_, hg'⟩
  · rw [hg x (fun hy ↦ (mem_sdiff.1 hy).2 hmem) (subset_siteNbhd _ _ hmem), hv, mul_assoc]
  have hmul := norm_mul_mul_sub_one_le hz hv' (show ‖(1 : Mat) - 1‖ ≤ 0 by simp)
  rw [mul_one, add_zero, mul_one] at hmul
  exact hmul.trans_eq (by ring)

end CoreLean.WilsonLoop.Label.AreSmallOld
