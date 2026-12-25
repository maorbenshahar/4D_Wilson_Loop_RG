module

public import CoreLean.RetainedLandauGaugeApriori
public import CoreLean.RetainedNestedDirichlet
public import CoreLean.WilsonLoop.Core.CriticalExpansion
public import CoreLean.WilsonLoop.Core.ReblockInvariance

/-!
# The operators of the pair of a regular base exist

For a configuration `U` and a `1`-form `J`, the operators `H`, `𝒢₁`, `H₁`, `G̃` of Core
`def:landau-operators` and `eq:second-operators` on a support are made of inverses of compressed
operators.  Upstream's `RetainedNestedDirichletPairData` is the statement that these inverses exist,
and that the averages keep the forms and functions with values in `𝔤ᶜ`.  The results on nested
domains and on the source at the cut (`lem:nested-dirichlet`, `lem:average-chain-rule`,
`lem:cut-source`) assume it.
This file proves it for `U` a regular base and `J` its current, critical or not, for every sequence
of domains and every support, from upstream's theorem on the critical configurations on one grid
(`RetainedSupportedCriticalBackgroundOnGrid`).

## Main definitions

* `CoreLean.WilsonLoop.HasPairData hG L eM₁ R₂ R₁ c`: on every support for the block size `L^{eM₁}`
  and `R₂`, the pair data exist at every base which satisfies `eq:base-setting` with a constant
  `α₀ ≤ c` on a neighbourhood `𝒩` of the support for the range `R₁`.

## Main statements

* `CoreLean.WalkLocal.RetainedNestedDirichletPairData.congr_base`: the pair data read the
  configuration and the current near the support.
* `CoreLean.WalkLocal.current_retainedBaseGaugeExtension`: the current of a base near the support is
  that of its extension by `1` off `𝒩`.
* `CoreLean.WalkLocal.retainedNestedDirichletPairData_retainedBaseReblock_iff`: the pair data do not
  read the block size.
* `CoreLean.WilsonLoop.exists_hasPairData`: there are `c > 0` and `R₁` such that `HasPairData` holds
  for all large `eM₁` and `R₂`.

## References

* Core, `def:landau-operators`, `thm:landau-operators`(i), `eq:second-operators`, `thm:support`,
  `lem:base-setting`(i), `eq:base-setting`, `lem:nested-dirichlet`, `lem:cut-source`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete CompressedInverse SFBounds
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)

/-! ### The operators of a reblocked sequence -/

namespace WalkLocal

section Reblock

variable (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m) (hG : G.LieInput)

local notation "T" => retainedBaseReblock S m hm hC

/-- The operator `Δ_{𝖺,D} - Δ''` of the reblocked sequence is that of the sequence. -/
theorem dirichletGcOperator_retainedBaseReblock :
    dirichletGcOperator (S := T) hG = dirichletGcOperator (S := S) hG := by
  funext ΩD U J
  unfold dirichletGcOperator
  rw [DeltaAD_retainedBaseReblock, dirichletDelta2_retainedBaseReblock]
  rfl

/-- The Green operator of the second equation of the reblocked sequence is that of the sequence. -/
theorem dirichletGc_retainedBaseReblock :
    dirichletGc (S := T) hG = dirichletGc (S := S) hG := by
  funext ΩD U J
  unfold dirichletGc
  rw [dirichletGcOperator_retainedBaseReblock]
  rfl

/-- **The pair data do not read the block size**: they are the same for the reblocked sequence. -/
theorem retainedNestedDirichletPairData_retainedBaseReblock_iff
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {J : Form1 N (SequenceAverages.N0 S)} :
    RetainedNestedDirichletPairData (S := T) hG ΩD U J ↔
      RetainedNestedDirichletPairData (S := S) hG ΩD U J := by
  have e₁ := congrFun₂ (retainedPropagatorInvertible_retainedBaseReblock (N := N) S hm hC hG) ΩD U
  have fine {F F' : Module.End ℂ (Form1 N (SequenceAverages.N0 S))} (h : F = F') :=
    congrArg (fun F ↦ IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) F)) h
  have layer {F F' : Module.End ℂ (Form1 N (SequenceAverages.N0 S))} (h : F = F') :=
    congrArg (fun F ↦ IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel (S := S) hG (ΩD := ΩD) U F))) h
  have e₂ := fine <| congrArg₂ (· - ·)
    (congrFun (congrFun₃ (DeltaAD_retainedBaseReblock (N := N) S hm hC hG) (fun _ ↦ True) logM U)
      1 |> fun h ↦ congrFun₂ h (S.ef ⁻¹' ΩD) (aC_ne S))
    (congrFun (dirichletDeltaPi_retainedBaseReblock (N := N) S hm hC hG)
      (retainedFunctionalData (S := T) ΩD U J))
  have e₃ := fine (congrFun₃ (dirichletGcOperator_retainedBaseReblock (N := N) S hm hC hG) ΩD U J)
  have e₄ := layer (congrFun (congrFun₃ (GsD_retainedBaseReblock (N := N) S hm hC hG)
    (fun _ ↦ True) logM U) 1 |> fun h ↦ congrFun₂ h (S.ef ⁻¹' ΩD) (aC_ne S))
  have e₅ := layer (congrFun (dirichletGpi_retainedBaseReblock (N := N) S hm hC hG)
    (retainedFunctionalData (S := T) ΩD U J))
  have e₆ := layer (congrFun₃ (dirichletGc_retainedBaseReblock (N := N) S hm hC hG) ΩD U J)
  have e₇ := congrArg (fun P : Module.End ℂ (BPt S → Mat) ↦
    ∀ f : Form0 N (SequenceAverages.N0 S), piF0 hG (S.ef ⁻¹' ΩD) f = f →
      P (Qpseq S (fun _ ↦ True) logM U f) = Qpseq S (fun _ ↦ True) logM U f)
    (congrFun (piB_retainedBaseReblock (N := N) S hm hC hG) (S.ef ⁻¹' ΩD))
  exact ⟨fun h ↦ ⟨e₁.mp h.base, e₂.mp h.first, e₃.mp h.second, e₄.mp h.baseLayer,
      e₅.mp h.firstLayer, e₆.mp h.secondLayer, e₇.mp h.scalarAverage, h.vectorAverage⟩,
    fun h ↦ ⟨e₁.mpr h.base, e₂.mpr h.first, e₃.mpr h.second, e₄.mpr h.baseLayer,
      e₅.mpr h.firstLayer, e₆.mpr h.secondLayer, e₇.mpr h.scalarAverage, h.vectorAverage⟩⟩

end Reblock

/-! ### The base near the support -/

variable {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {U U' : Config N (SequenceAverages.N0 S)}
  {J J' : Form1 N (SequenceAverages.N0 S)}

/-- **The pair data read the configuration and the current near the support** (upstream's
`retained_pair_operator_locality` for the operators). -/
theorem RetainedNestedDirichletPairData.congr_base
    (h : RetainedNestedDirichletPairData hG ΩD U J) (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hJ : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J i x = J' i x) :
    RetainedNestedDirichletPairData hG ΩD U' J' := by
  have hW := (retained_landau_wide_domain_conditions ΩD hΩ).1
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hn := hn_of_mM S hm
  have hD (x) (hx : S.ef x ∈ S.Ω 1) : x ∈ S.ef ⁻¹' ΩD := hW x x hx (by rw [dinf_self'']; omega)
  have hUD (i x) (hx : x ∈ S.ef ⁻¹' ΩD) (_ : x + unit _ i ∈ S.ef ⁻¹' ΩD) : U i x = U' i x :=
    hU i x (mem_nearD_of_mem hx)
  have hQp := Qpseq_local' hRM' hn hD hW hUD
  have hQ := Qseq_local' hRM' hn hD hW hUD
  have hT := DeltaAD_local hG hU hQp hQ 1 (aC_ne S)
  obtain ⟨-, -, -, hπ, hGπ, -, hΔ, -, -, -, -, hGc, -⟩ :=
    retained_pair_operator_locality hG ΩD U U' J J' hW hm hRM' hU hJ
  have hker (F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) :
      retainedLayerGreenKernel hG (ΩD := ΩD) U F = retainedLayerGreenKernel hG (ΩD := ΩD) U' F := by
    funext c p
    unfold retainedLayerGreenKernel
    rw [hQ, QseqStar_local hQ]
  have hcomp (C : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) :
      ckern (piF1 hG (S.ef ⁻¹' ΩD))
          (DeltaAD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S) - C) =
        ckern (piF1 hG (S.ef ⁻¹' ΩD))
          (DeltaAD S hG (fun _ ↦ True) logM U' 1 (S.ef ⁻¹' ΩD) (aC_ne S) - C) := by
    simp only [ckern, mul_sub, sub_mul, hT]
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := DeltaP_local hG hU hQp 1
    simp only [SequenceSymmetry.UnitG', ckern] at h1 ⊢
    rw [this] at h1
    exact h1
  · have := Mop_local hG hU hQp 1
    unfold UnitMD at h2 ⊢
    exact this ▸ h2
  · simp only [ckern, hT] at h3 ⊢
    exact h3
  · rw [hcomp, hπ] at h4
    exact h4
  · unfold dirichletGcOperator at h5 ⊢
    rw [hcomp, hΔ] at h5
    exact h5
  · rw [hker, GsD_local hG hU hQp hQ 1 (aC_ne S)] at h6
    exact h6
  · rw [hker, hGπ] at h7
    exact h7
  · rw [hker, hGc] at h8
    exact h8
  · rwa [hQp] at h9
  · rwa [hQ] at h10

omit [NeZero N] in
/-- **The current of a base near the support is that of its extension** by `1` off the set `𝒩` of
`lem:base-setting`(i). -/
theorem current_retainedBaseGaugeExtension {m R₁ : ℕ} {Z : Set (Site (SequenceAverages.N0 S))}
    (hZ : RetainedBaseNeighbourhood S m R₁ ΩD Z) (U : Config N (SequenceAverages.N0 S))
    (i : Fin 4) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ nearD S (S.ef ⁻¹' ΩD)) :
    current (aC S) hG (retainedBaseGaugeExtension (S := S) Z U) i x = current (aC S) hG U i x := by
  classical
  have hball {z : Site (SequenceAverages.N0 S)} (hz : dist (S.ef z) (S.ef x) ≤ 2 * a0 S) :
      z ∈ Z := by
    refine retained_base_near_sites_two ΩD Z hZ x hx z ?_
    rw [WalkFamilies.dist_ef_eq] at hz
    exact_mod_cast le_of_mul_le_mul_right hz (a0_pos S)
  have key {ν : Fin 4} {y : Site (SequenceAverages.N0 S)}
      (hy : y ∈ ({x, x - unit _ ν} : Finset _)) :
      SupportCont.BondsAgree (retainedBaseGaugeExtension (S := S) Z U) U ν i y := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := RetainedGauge.current_stencil_in_ball x i ν hy
    exact ⟨ite_eq_left ⟨hball h₀, hball h₁⟩, ite_eq_left ⟨hball h₁, hball h₃⟩,
      ite_eq_left ⟨hball h₂, hball (by rw [add_right_comm]; exact h₃)⟩,
      ite_eq_left ⟨hball h₀, hball h₂⟩⟩
  exact SupportCont.current_local _ hG _ _ i x fun ν _ ↦ ⟨key (by simp), key (by simp)⟩

end WalkLocal

/-! ### The pair data at a regular base -/

namespace WilsonLoop

open RetainedVariational RetainedGauge WalkLocal

/-- **The operators of the pair of a regular base exist** (Core, `thm:landau-operators`(i) with
`eq:second-operators` and `thm:support`), at fixed numbers: on every sequence of domains `D` for
`M₁ = L^{eM₁}` and `R₂` and every support `W` of it (the torus included, `DomainSeq.Support.univ`),
for every gauge field `U` which satisfies `eq:base-setting` with a constant `α₀ ≤ c` on a set `𝒩` as
in `lem:base-setting`(i) for the range `R₁`, upstream's pair data hold on `W` at `U` and its
current.  `U` is not assumed critical. -/
def HasPairData (hG : G.LieInput) (L eM₁ R₂ R₁ : ℕ) (c : ℝ) : Prop :=
  HoldsOnSupportsAt L eM₁ R₂ fun {S} _ _ _ _ D W ↦
    ∀ (U : GField G S.size) (𝒩 : Set (Site (SequenceAverages.N0 D.toSeqDom))) (α₀ : ℝ),
      0 ≤ α₀ → α₀ ≤ c → RetainedBaseNeighbourhood D.toSeqDom eM₁ R₁ (S.toTorus W) 𝒩 →
      RetainedBaseFieldBounds (S := D.toSeqDom) hG 𝒩 (U.toConfig.cast D.size_eq_N0) α₀ →
      RetainedNestedDirichletPairData (S := D.toSeqDom) hG (S.toTorus W)
        (U.toConfig.cast D.size_eq_N0)
        (current (aC D.toSeqDom) hG (U.toConfig.cast D.size_eq_N0))

/-- The pair data for larger numbers `eM₁`, `R₂`, `R₁` and a smaller constant. -/
theorem HasPairData.mono {L eM₁ eM₁' R₂ R₂' R₁ R₁' : ℕ} {c c' : ℝ}
    (h : HasPairData hG L eM₁ R₂ R₁ c) (he : eM₁ ≤ eM₁') (hR₂ : R₂ ≤ R₂') (hR₁ : R₁ ≤ R₁')
    (hc : c' ≤ c) : HasPairData hG L eM₁' R₂' R₁' c' :=
  HoldsOnSupportsAt.mono h (fun _ _ hD U 𝒩 α₀ hα₀ hα₀c h𝒩 ↦
    hD U 𝒩 α₀ hα₀ (hα₀c.trans hc) (h𝒩.mono he hR₁)) he hR₂

/-- **The pair data from upstream's theorem on one grid** `L^{m₁}`, `R₁`. -/
theorem exists_hasPairData_of_grid {L m₁ R₁ : ℕ} {β : ℝ} (hL : 3 ≤ L) (hm₂ : 2 ≤ m₁)
    (hB : RetainedSupportedCriticalBackgroundOnGrid hG L m₁ R₁ β) :
    ∃ (R₀ : ℕ) (c : ℝ), 0 < c ∧ HasPairData hG L m₁ R₀ R₁ c := by
  obtain ⟨P, ϱ, c₀, BBox, θ, Bd, c₄, κ, κ', a₄, a₅, B₅, t, -, -, hc₀, -, -, -, -, -, -, -, -, -,
    ha₅, -, -, href⟩ := hB
  have hCpf : 0 < retainedPlaquetteCoefficient L R₁ BBox := one_pos.trans_le (le_max_left _ _)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨max ⌈ϱ⌉₊ (21 * L), min c₀ (a₅ / (((L : ℝ) ^ m₁ + 1) *
    retainedPlaquetteCoefficient L R₁ BBox)), by positivity, ?_⟩
  intro S e he R _ D hD heM₁ W U 𝒩 α₀ hα₀ hα₀c h𝒩 hU
  have hSL : S.L = L := hD.L_eq
  set T := (D.reblock m₁ hD.eM₁_le).toSeqDom with hT
  have hTRM : T.R * T.L ^ T.mM = R * S.L ^ e := DomainSeq.reblock_mul_pow S hD.eM₁_le R
  have hRM : max ⌈ϱ⌉₊ (21 * L) ≤ R * S.L ^ e :=
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))).trans hD.R₂_mul_le
  have hϱ : ϱ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [hTRM]
    exact (Nat.le_ceil ϱ).trans (by exact_mod_cast (le_max_left _ _).trans hRM)
  have hRM2 : 2 * S.L ≤ R * S.L ^ e := by
    have := (le_max_right _ _).trans hRM
    omega
  obtain ⟨hΩ, hW, hcell⟩ := W.toSeqDom_reblock_conditions hD.eM₁_le (by
    have := le_max_right ⌈ϱ⌉₊ (21 * L)
    omega)
  have hten : 10 * T.L ^ m₁ < T.L ^ T.mT := hD.ten_mul_lt_toSeqDom_reblock
  have hT16 : 16 ≤ ellT T.L T.mT := by
    have h8 : 8 ≤ T.L ^ T.mT := by have := pow_pos T.Lpos m₁; omega
    have h8' : (8 : ℝ) ≤ (T.L : ℝ) ^ T.mT := by exact_mod_cast h8
    change 16 ≤ 2 * (T.L : ℝ) ^ T.mT
    linarith only [h8']
  have hcar (μ : Fin 4) (x : Site (SequenceAverages.N0 D.toSeqDom)) :
      U.toConfig.cast D.size_eq_N0 μ x ∈ G.carrier := by
    rw [← GField.toConfig_cast]
    exact (U.cast D.size_eq_N0 μ x).2
  have h := (href T hSL rfl hϱ hT16 hten (S.toTorus W.sites) hΩ hW hcell 𝒩 h𝒩
    (U.toConfig.cast D.size_eq_N0) α₀ hα₀ (hα₀c.trans (min_le_left _ _)) (fun μ x _ ↦ hcar μ x)
    hU (by
      have := (le_div_iff₀ (by positivity)).1 (hα₀c.trans (min_le_right _ _))
      linarith)).nested
  have h := (retainedNestedDirichletPairData_retainedBaseReblock_iff D.toSeqDom hD.eM₁_le _ hG).1 h
  exact h.congr_base (S := D.toSeqDom) hΩ (hm₂.trans hD.eM₁_le) hRM2
    (fun i x hx ↦ retainedBaseGaugeExtension_eq_of_mem_nearD h𝒩 _ i hx)
    fun i x hx ↦ current_retainedBaseGaugeExtension h𝒩 _ i hx

/-- **The operators of the pair of a regular base exist**, for `L ≥ 3`: there are `c > 0` and `R₁`,
which depend on `L` and `G` only, such that `HasPairData` holds for all large `eM₁` and `R₂`; it
then holds for larger ranges and smaller constants, `HasPairData.mono`. -/
theorem exists_hasPairData [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ (m₁ R₀ R₁ : ℕ) (c : ℝ), 0 < c ∧
      ∀ eM₁ R₂, m₁ ≤ eM₁ → R₀ ≤ R₂ → HasPairData hG L eM₁ R₂ R₁ c := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, 0, 0, 1, one_pos, fun _ _ _ _ S e he R _ D hD ↦ absurd (hD.L_eq ▸ S.odd_L) hodd⟩
  obtain ⟨m₁, R₁, -, -, -, -, -, -, -, -, hm₂, -, -, -, -, -, -, -, -, -, hB, -⟩ :=
    exists_retainedVariationalProblemOnSupportAt_with_grid (SeqDom.torus L hodd hL) hG
      G.isClosed_mats G.isConnected_carrier (βb := 3 / 4) (by norm_num) (by norm_num) 0
  obtain ⟨R₀, c, hc, h⟩ := exists_hasPairData_of_grid hL hm₂ hB
  exact ⟨m₁, R₀, R₁, c, hc, fun _ _ he hR ↦ h.mono he hR le_rfl le_rfl⟩

end WilsonLoop

end CoreLean
