module

public import CoreLean.WilsonLoop.Core.BoxShellWeight
public import CoreLean.WilsonLoop.Core.ScalesPlaquetteFactor
public import CoreLean.WilsonLoop.Core.SupportPlusNeighbourhood
public import CoreLean.WilsonLoop.Core.TermLayerPlaquettes
public import CoreLean.WilsonLoop.Proof.CascadeSmallness
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.RunBackgroundCritical

/-!
# The backgrounds in the first regular sum

## Main statements

* `Label.LayerPlaquettesLE.plaqDev_le_of_base_layer` accounts for a plaquette crossing
  layers with a factor `L²` in the deviation.
* `WLConstruction.plaqDev_le_historyDensity` applies this to the contributing fields of
  a term of a history density.
* `eventually_small_layerPlaquettes` makes the bound in layer units uniformly small.

## Implementation notes

Core `prop:history-regular`(ii) assigns a plaquette to its least corner layer. The
counterterm uses the layer of the base point. Only the monotonicity of the cascade
threshold is needed to compare them. The constant `K_b` is nonnegative whenever the
plaquette estimate applies, even though its sign is free in the parameter structure.

## References

Core `sec:regular-values`, “The background” and “The counterterm by base points”,
`eq:layer-plaquettes-all`, `lem:cascade-factor`, `eq:theorem-two`.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace CoreLean.WilsonLoop

variable {N L : ℕ} {G : GaugeGroup N}

/-- **Change from the least layer to the base layer** (Core `eq:layer-plaquettes-all`,
`sec:regular-values`). For a plaquette based in the cell of a point of `Γ_i`, `i ≥ 1`,
the least corner layer is `i` or `i-1`. The loss is at most `L²` in the deviation,
hence `L⁴` in its square. -/
theorem Label.LayerPlaquettesLE.plaqDev_le_of_base_layer {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {U : GField G C.size} {B : ℝ} {ε : ℕ → ℝ}
    (h : ℓ.LayerPlaquettesLE U fun l ↦ B * ε l) (hp : ∀ l ≤ n, 0 < ε l)
    (hm : MonotoneOn ε (Set.Iic n)) {i : ℕ} {hi : i ≤ C.k} (hi₁ : 1 ≤ i)
    {x : Site C.size} (hx : (C.cells i hi).cubeOf x ∈ ℓ.toDomainSeq.layer i hi)
    {μ ν : Fin 4} (hne : μ ≠ ν) :
    (plaqDev U (x, μ, ν) : ℝ) ≤ (C.L : ℝ) ^ 2 * (B * ε i) * (C.spacing 0 / C.spacing i) ^ 2 := by
  have he := ℓ.toDomainSeq.cubeOf_mem_layer_iff.1 hx
  have hin := he.le.trans (ℓ.sc_le x)
  have hw := ℓ.Ω_one_subset_support (hi₁.trans hin) (ℓ.le_sc_iff.1 (hi₁.trans he.le))
  have hs : plaqCorners x μ ν ⊆ ℓ.supportPlus := fun _ hz ↦
    ℓ.mem_supportPlus_of_dinf_le hw
      ((dinf_le_one_of_mem_plaqCorners hne hz (mem_plaqCorners_self ..)).trans
        (Nat.mul_pos (pow_pos C.L_pos _) C.L_pos))
  obtain ⟨z, hz, hmin⟩ := exists_min_image (plaqCorners x μ ν) ℓ.toDomainSeq.toDomSeq.sc
    ⟨x, mem_plaqCorners_self ..⟩
  have hzi := (hmin x (mem_plaqCorners_self ..)).trans he.ge
  have hiz := he.le.trans (ℓ.toDomainSeq.toDomSeq.sc_le_succ_of_mem_plaqCorners
    ℓ.one_le_toDomSeq_RM hne hz (mem_plaqCorners_self ..))
  have hd := h _ (ℓ.sc_le z) x μ ν hne hs hmin ⟨z, hz, rfl⟩
  have hB := nonneg_of_mul_nonneg_left
    ((mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)).trans hd) (hp _ (ℓ.sc_le z))
  rw [C.toScales.le_mul_spacing_zero_div_sq_iff']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_left (hm (ℓ.sc_le z) hin hzi) hB)) (sq_nonneg (C.L : ℝ)))
  rw [← mul_assoc, ← mul_pow, ← pow_succ']
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast C.L_pos) hiz) _)
    (NNReal.coe_nonneg _)

namespace ZeroCouplingSetting

variable [NeZero N] [CompactSpace G.carrier] [NeZero L] {P : ZeroCouplingSetting G L}
  {T : TermConstants}

namespace WLConstruction

variable (w : P.WLConstruction T) (S : w.PC.TubeSetting)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) {n : ℕ} (hn : n ≤ S.k)

/-- Core `prop:history-regular`(ii) at every field in the history set where the
test function is nonzero. The step coefficients used in forming the terms are arbitrary. -/
theorem layerPlaquettesLE_historyDensity (hn₁ : 1 ≤ n)
    (t : CoreTerm S.cubeSystem G n)
    (ht : t ∈ Set.range (S.historyDensity (w.runFamily.runData S) β x n hn).term)
    {y : t.Field} (hy : y ∈ t.history) (hχ : t.testFunction (w.runFamily.runData S).c y ≠ 0) :
    t.label.LayerPlaquettesLE (t.backgroundField y) fun l ↦
      w.Hc.Kb P.K.B₃ * w.PC.admissibleConstants.cascadeBackgroundThreshold L S.ref l := by
  obtain ⟨i, rfl⟩ := ht
  have hp := (w.hasPlaquetteHistories S).historyLayerPlaquettes (w.runFamily.isRunData S)
  rw [(w.hasPreCouplingNumbers S).B₃_eq] at hp
  exact CoreTerm.layerPlaquettesLE_backgroundField
    (S.stateLocal_historyForm _ β x n hn i)
    (S.hasHistories_historyDensity _ β x hn i)
    ((w.runFamily.runData S).hasAxialBackground_term_run _ _ n hn i) hp hn₁ hy hχ

/-- **The background at a base point in layer `l ≥ 1`** (Core `sec:regular-values`).
The deviation bound includes the crossing factor even when the other corners lie outside
the layer. -/
theorem plaqDev_le_historyDensity (t : CoreTerm S.cubeSystem G n)
    (ht : t ∈ Set.range (S.historyDensity (w.runFamily.runData S) β x n hn).term)
    {y : t.Field} (hy : y ∈ t.history) (hχ : t.testFunction (w.runFamily.runData S).c y ≠ 0)
    {l : ℕ} {hl : l ≤ S.cubeSystem.k} (hl₁ : 1 ≤ l) {z : Site S.cubeSystem.size}
    (hz : (S.cubeSystem.cells l hl).cubeOf z ∈ t.label.toDomainSeq.layer l hl)
    {μ ν : Fin 4} (hne : μ ≠ ν) :
    (plaqDev (t.backgroundField y) (z, μ, ν) : ℝ) ≤ (L : ℝ) ^ 2 *
      (w.Hc.Kb P.K.B₃ * w.PC.admissibleConstants.cascadeBackgroundThreshold L S.ref l) *
      (S.cubeSystem.spacing 0 / S.cubeSystem.spacing l) ^ 2 := by
  have hn₁ := hl₁.trans ((t.label.toDomainSeq.cubeOf_mem_layer_iff.1 hz).le.trans
    (t.label.sc_le z))
  exact (w.layerPlaquettesLE_historyDensity S β x hn hn₁ t ht hy hχ).plaqDev_le_of_base_layer
    (fun i _ ↦ AdmissibleConstants.cascadeBackgroundThreshold_pos w.PC.odd_L.pos
      (S.ref_pos i) (S.ref_lt_one i))
    (fun _ _ _ _ hij ↦ (w.hasPlaquetteHistories S).2.cascadeBackgroundThreshold_le hij)
    hl₁ hz hne

end WLConstruction

/-- **Uniform smallness of the layer bound including the crossing factor** (Core
`lem:cascade-factor`, `sec:regular-values`). The threshold on `γ` is independent of the torus
and the layer, for any prescribed positive bound. -/
theorem eventually_small_layerPlaquettes (P : ZeroCouplingSetting G L) (T : TermConstants)
    (C : PreCouplingConstants L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (R : P.WLConstruction T → Prop) {a : ℝ} (ha : 0 < a) :
    P.ForallWLConstructionsBelow T C eMc O Hc R fun w ↦ ∀ S : w.PC.TubeSetting, ∀ l,
      (L : ℝ) ^ 2 * (w.Hc.Kb P.K.B₃ *
        w.PC.admissibleConstants.cascadeBackgroundThreshold L S.ref l) ≤ a := by
  have he : ∀ᶠ e : ℝ in 𝓝 0, (L : ℝ) ^ 2 * (Hc.Kb P.K.B₃ * e) ≤ a :=
    (show Continuous fun e : ℝ ↦ (L : ℝ) ^ 2 * (Hc.Kb P.K.B₃ * e) by fun_prop).continuousAt
      |>.eventually (eventually_le_nhds (by simpa using ha))
  refine ⟨.const 1 one_pos, ?_⟩
  filter_upwards [C.eventually_cascadeBackgroundThreshold_ref he] with γ h w hw _ _
  obtain ⟨hγ, heq⟩ := hw.exists_PC_eq
  rw [hw.Hc_eq, heq]
  exact h hγ

end ZeroCouplingSetting

end CoreLean.WilsonLoop
