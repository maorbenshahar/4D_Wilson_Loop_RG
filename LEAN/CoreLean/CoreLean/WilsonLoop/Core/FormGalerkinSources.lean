module

public import CoreLean.WilsonLoop.Core.FormDefect

/-!
# The three sources of the one-form Galerkin error

## Main definitions and statements

* `gradUT` is the transpose of the full covariant gradient.
* `formSourceMapₗ` acts on a site field with entries `s₂`, `s₁`, `ℓ s₀`.
* `HasFormDefectSources.hasCompressedFormSources` gives the compressed pairing
  and the weighted bound for that map.
* `exists_formGalerkin_inputs` combines the defect and propagator estimates at
  common thresholds for `exists_formGalerkin_bound` on enlargements `b ≤ 4`.
* `exists_formGalerkin_inputs_of_estimates` and `exists_formGalerkin_bound_of_inputs`
  give the same reductions for any range of enlargements. For `b ≥ 5` the estimates
  are missing even with smallness through `b + 9`.

## Implementation notes and references

Supplement `prop:form-defect`, `lem:form-lift`, `prop:form-galerkin` and
[WL] `lem:shell-reduction`. The value source carries the spacing of the
block in its norm. Its inverse occurs only in the pairing.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages ConcretePairing
  PairConcrete SFBounds SmallFieldBlocks SmallFieldDecay RetainedSmallField
  WalkLocal WilsonLoop Real Transports

variable {N : ℕ}

namespace Transports

variable {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n)

/-- Transpose of the full gradient in Supplement `prop:form-defect`.
Apply the covariant divergence to each column, including the diagonal. -/
def gradUT (t : Form2 N n) : Form1 N n :=
  fun ν ↦ Ds1L a U (fun μ ↦ t μ ν)

/-- Summation by parts for the gradient term in Supplement `prop:form-defect`. -/
theorem pairForm1_gradUT (F : Form1 N n) (t : Form2 N n) :
    (∑ μ, ∑ ν, pair0 a (gradU a U F (μ, ν)) (t μ ν)) = pairForm1 a F (gradUT a U t) := by
  rw [pairForm1_apply, pair1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [gradUT, Ds1L_apply]
  unfold Ds1
  rw [pair0_sum_right]
  exact Finset.sum_congr rfl fun μ _ ↦ pair0_Dfw a U μ (F ν) (t μ ν)

end Transports

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Src" => Mat × (Fin 4 → Fin 4 → Mat) × (Fin 4 → Mat)

namespace SequenceOperators

variable (S : SeqDom)
local notation "n₀" => SequenceAverages.N0 S

/-- Site coordinates for the three sources in [WL] `eq:defect-sources`.
The third entry incorporates the spacing of the shell containing the site. -/
def formSources (w : Form0 N n₀) (t : Form2 N n₀) (v : Form1 N n₀) (x : Site n₀) : Src :=
  (w x, fun μ ν ↦ t μ ν x, fun ρ ↦ (sp S.L S.k (S.toDomSeq.sc x) : ℂ) • v ρ x)

/-- The product norm is bounded by the sum in [WL] `eq:defect-sources`. -/
theorem SourceBound.norm_formSources_le {β C : ℝ} {M w t v}
    (h : SourceBound (N := N) S β C M w t v) (y : detB S.toDomSeq)
    {x : Site n₀} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
    ‖formSources S w t v x‖ ≤ C * shellWeight S.L β ((S.toDomSeq.sc y : ℤ) - 1) * M y := by
  have hℓ := SeqDom.sp_pos (k := S.k) S.Lpos (S.toDomSeq.sc y)
  have hb := h y x hx
  have hw := (le_add_of_nonneg_right (norm_nonneg (t 0 0 x))).trans
    ((le_add_of_nonneg_right (mul_nonneg hℓ.le (norm_nonneg _))).trans (hb 0 0 0))
  have hn := (norm_nonneg _).trans hw
  rw [formSources, sc_of_mem_blk S y.2 hx, Prod.norm_mk, Prod.norm_mk]
  refine max_le hw (max_le ((pi_norm_le_iff_of_nonneg hn).mpr fun μ ↦
    (pi_norm_le_iff_of_nonneg hn).mpr fun ν ↦ ?_) ((pi_norm_le_iff_of_nonneg hn).mpr fun ρ ↦ ?_))
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (mul_nonneg hℓ.le (norm_nonneg _))).trans (hb μ ν 0))
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
    exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (hb 0 0 ρ)

/-- Addition of the two contributions in Supplement `prop:form-defect`. -/
theorem formSources_add (w w' : Form0 N n₀) (t t' : Form2 N n₀) (v v' : Form1 N n₀) :
    formSources S (w + w') (t + t') (v + v') =
      formSources S w t v + formSources S w' t' v' := by
  funext x
  simp [formSources, smul_add, Prod.mk_add_mk, funext_iff]

end SequenceOperators

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))

local notation "nB" => SequenceAverages.N0 s.fine
local notation "a" => aC s.fine

/-- The source representing the defect in Supplement `prop:form-galerkin`.
Undo the spacing on the value component before testing against a one-form. -/
def formSourceMap (f : Site nB → Src) : Form1 N nB :=
  D0L a U (fun x ↦ (f x).1) + gradUT a U (fun μ ν x ↦ (f x).2.1 μ ν) +
    fun ρ x ↦ (sp S.L (S.k + 1) (s.fine.toDomSeq.sc x) : ℂ)⁻¹ • (f x).2.2 ρ

/-- The complex linear map on sources in Supplement `prop:form-galerkin`. -/
def formSourceMapₗ : (Site nB → Src) →ₗ[ℂ] Form1 N nB where
  toFun := s.formSourceMap U
  map_add' f g := by
    unfold formSourceMap gradUT
    rw [add_add_add_comm, add_add_add_comm (D0L _ _ _)]
    congr 1
    · exact congrArg₂ (· + ·)
        (map_add (D0L a U) (fun x ↦ (f x).1) (fun x ↦ (g x).1))
        (funext fun ν ↦ map_add (Ds1L a U) (fun μ x ↦ (f x).2.1 μ ν)
          (fun μ x ↦ (g x).2.1 μ ν))
    · exact funext fun ρ ↦ funext fun x ↦ smul_add _ ((f x).2.2 ρ) ((g x).2.2 ρ)
  map_smul' c f := by
    unfold formSourceMap gradUT
    rw [RingHom.id_apply, smul_add, smul_add]
    congr 1
    · exact congrArg₂ (· + ·) (map_smul (D0L a U) c (fun x ↦ (f x).1))
        (funext fun ν ↦ map_smul (Ds1L a U) c (fun μ x ↦ (f x).2.1 μ ν))
    · exact funext fun ρ ↦ funext fun x ↦ smul_comm _ c ((f x).2.2 ρ)

@[simp] theorem formSourceMapₗ_apply (f : Site nB → Src) :
    s.formSourceMapₗ U f = s.formSourceMap U f := rfl

/-- The three pairings in Supplement `prop:form-defect` for arbitrary site data. -/
theorem pairForm1_formSourceMap (f : Site nB → Src) (F : Form1 N nB) :
    pairForm1 a F (s.formSourceMap U f) =
      pairForm0 a (Ds1 a U F) (fun x ↦ (f x).1) +
      actionPair s.fine U F (fun μ ν x ↦ (f x).2.1 μ ν)
        (fun ρ x ↦ (sp S.L (S.k + 1) (s.fine.toDomSeq.sc x) : ℂ)⁻¹ • (f x).2.2 ρ) := by
  rw [formSourceMap, map_add, map_add, pairForm1_symm _ F (D0L _ _ _), D0L_transpose,
    wpair_symm, actionPair, pairForm1_gradUT, add_assoc]
  rfl

/-- Reconstruct the pairing of Supplement `prop:form-defect` from its three
sources with the shell spacing included in the last coordinate. -/
theorem pairForm1_formSourceMap_formSources (w : Form0 N nB) (t : Form2 N nB)
    (v F : Form1 N nB) :
    pairForm1 a F (s.formSourceMapₗ U (formSources s.fine w t v)) =
      pairForm0 a (Ds1 a U F) w + actionPair s.fine U F t v := by
  rw [formSourceMapₗ_apply, pairForm1_formSourceMap]
  have hv : (fun ρ x ↦ (sp S.L (S.k + 1) (s.fine.toDomSeq.sc x) : ℂ)⁻¹ •
      (formSources s.fine w t v x).2.2 ρ) = v := by
    funext ρ x
    exact inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (SeqDom.sp_pos S.Lpos _).ne') _
  rw [hv]
  rfl

/-- In [WL] `eq:weighted-shell-norm` the term at the block itself has weight one. -/
theorem le_formWeightedShellNorm (u : detB s.fine.toDomSeq → ℝ) (δ : ℝ)
    (y : detB s.fine.toDomSeq) :
    u y ≤ weightedShellNorm s.formDist s.formSpacing δ u y := by
  have hℓ : 0 < s.formSpacing y := SeqDom.sp_pos S.Lpos _
  have hd : s.formDist y y = 0 := by simp [formDist, Summation.ContSeq.dd, wdist_self]
  simpa [hd, div_self hℓ.ne'] using
    le_weightedShellNorm s.formDist s.formSpacing δ u y y

variable [NeZero N] {G : GaugeGroup N} {s} {U} {D : Set (Site (SequenceAverages.N0 s.fine))}
  {hG : G.LieInput}

/-- The sources in Supplement `prop:form-defect` at unit penalty give the
compressed identity and the weighted bound required by [WL] `lem:shell-reduction`. -/
theorem HasFormDefectSources.hasCompressedFormSources {β δ₀ C : ℝ}
    (h : s.HasFormDefectSources U D hG 1 β δ₀ C) (hC : 0 ≤ C) :
    s.HasCompressedFormSources hG U D β δ₀ (2 * C) (localFormNorm s.fine U β)
      (s.formSourceMapₗ U) := by
  intro A hA
  obtain ⟨t, v, w, t', v', heq, ha, hg⟩ := h A hA
  refine ⟨formSources s.fine w (t + t') (v + v'), fun F hF ↦ ?_, fun y x hx ↦ ?_⟩
  · exact (heq F hF).trans
      (s.pairForm1_formSourceMap_formSources U w (t + t') (v + v') F).symm
  · have hsum := formSources_add s.fine 0 w t t' v v'
    rw [zero_add] at hsum
    rw [hsum, Pi.add_apply, two_mul, add_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hg.norm_formSources_le s.fine y hx))
    exact (ha.norm_formSources_le s.fine y hx).trans (mul_le_mul_of_nonneg_left
      (s.le_formWeightedShellNorm _ _ y) (mul_nonneg hC (shellWeight_nonneg (by positivity))))

/-- Increase the constant for the sources in [WL] `eq:defect-sources`. -/
theorem HasCompressedFormSources.mono {β δ K K' : ℝ} {u R}
    (h : s.HasCompressedFormSources hG U D β δ K u R) (hK : K ≤ K')
    (hu : ∀ A y, 0 ≤ u A y) : s.HasCompressedFormSources hG U D β δ K' u R := by
  intro A hA
  obtain ⟨f, heq, hf⟩ := h A hA
  refine ⟨f, heq, fun y x hx ↦ (hf y x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (shellWeight_nonneg (by positivity)))
    ((hu A y).trans (s.le_formWeightedShellNorm _ _ y))

/-- Increase the common propagator constant in Supplement `prop:form-galerkin`. -/
theorem HasFormGalerkinEstimates.mono {δ K K' : ℝ} {u R}
    (h : s.HasFormGalerkinEstimates hG U D δ K u R) (hK : K ≤ K') :
    s.HasFormGalerkinEstimates hG U D δ K' u R := by
  have hℓ (w) : 0 < s.formSpacing w := SeqDom.sp_pos S.Lpos _
  refine { h with local_bound := ?_, lift_bound := h.lift_bound.mono ?_ }
  · intro w g hg v
    exact (h.local_bound w g hg v).trans (by have := hℓ v; gcongr)
  · intro y w
    refine mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg fun v _ ↦ ?_)
    have := hℓ y
    have := hℓ w
    positivity

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The propagator part of Supplement `prop:form-galerkin`, with the local form
norm and the map of the three sources fixed. Assumed here: the face bound, the
preservation of the constraints and the tails of the lift (expected from Supplement
`lem:form-lift`(i)–(iii)), and the invertibility and decay bounds of the
one-form propagators `GsD` of both local sequences (expected from Core
`thm:propagators`(i), (iv), (v), (viii)). -/
theorem exists_formGalerkin_estimates (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁,
      OnLocalCubes G L m₀ e₀ d₀ α δ fun b t U D ↦ b ≤ 4 →
        t.HasFormGalerkinEstimates hG U D δ K (localFormNorm t.fine U β)
          (t.formSourceMapₗ U) := by
  sorry

omit [CompactSpace G.carrier] in
/-- Assemble the inputs of Supplement `prop:form-galerkin` on any common range of
enlargements. The propagator and defect estimates may have different thresholds
and rates. Neither the choice of their common constants nor the compression of
the defect uses a bound on the enlargement. -/
theorem exists_formGalerkin_inputs_of_estimates (hG : G.LieInput) (L : ℕ)
    (allowed : ℕ → Prop)
    (estimates : ∃ (m e d : ℕ) (α δ₁ : ℝ), 0 < α ∧ δ₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₁,
        OnLocalCubes G L m e d α δ fun b t U D ↦ allowed b →
          t.HasFormGalerkinEstimates hG U D δ K (localFormNorm t.fine U β)
            (t.formSourceMapₗ U))
    (sources : ∃ (m e d : ℕ) (α δ₂ : ℝ), 0 < α ∧ δ₂ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) δ₂,
        OnLocalCubes G L m e d α δ fun b t U D ↦ allowed b →
          t.HasFormDefectSources U D hG 1 β δ C) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
      OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun b t U D ↦ allowed b → ∃ u R,
        t.HasFormGalerkinEstimates hG U D δ₀ K u R ∧
        t.HasCompressedFormSources hG U D β δ₀ K u R := by
  obtain ⟨m₁, e₁, d₁, α₁, δ₁, ha₁, hδ₁, estimates⟩ := estimates
  obtain ⟨m₂, e₂, d₂, α₂, δ₂, ha₂, hδ₂, sources⟩ := sources
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁.1 hδ₂.1
  refine ⟨max m₁ m₂, max e₁ e₂, max d₁ d₂, min α₁ α₂, δ, lt_min ha₁ ha₂,
    ⟨hδ, (min_le_left _ _).trans hδ₁.2⟩, ?_⟩
  intro β hβ
  obtain ⟨K, hK, he⟩ := estimates β hβ
  obtain ⟨C, hC, hs⟩ := sources β hβ
  refine ⟨max K (2 * C), hK.trans_le (le_max_left _ _), ?_⟩
  have he' := (he δ ⟨hδ, min_le_left _ _⟩).mono (le_max_left _ m₂)
    (le_max_left _ e₂) (le_max_left _ d₂) (min_le_left _ α₂)
  have hs' := (hs δ ⟨hδ, min_le_right _ _⟩).mono (le_max_right m₁ _)
    (le_max_right e₁ _) (le_max_right d₁ _) (min_le_right α₁ _)
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv hb
  have localEst := he' S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv hb
  have defect := hs' S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hl hu hv hb
  refine ⟨_, _, localEst.mono (le_max_left _ _), ?_⟩
  exact (defect.hasCompressedFormSources hC.le).mono (le_max_right _ _)
    (localFormNorm_nonneg (s.cubeShift b hme heM hj c hj₀).fine U β)

/-- Combine the two uniform estimates for Supplement `prop:form-galerkin`
at unit penalty on the enlargements `b ≤ 4` of Core `def:walk-cubes`(ii).
The thresholds and rate are chosen before the exponent.
The propagator part is assumed in `exists_formGalerkin_estimates`. The defect
sources come from `exists_formDefect_sources_for_galerkin`. -/
theorem exists_formGalerkin_inputs (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
      OnGalerkinCubes G L m₀ e₀ d₀ α δ₀ fun t U D ↦ ∃ u R,
        t.HasFormGalerkinEstimates hG U D δ₀ K u R ∧
        t.HasCompressedFormSources hG U D β δ₀ K u R := by
  obtain ⟨m, e, d, α, δ, hα, hδ, sources⟩ :=
    exists_formDefect_sources_for_galerkin hG L hodd hL
  exact exists_formGalerkin_inputs_of_estimates hG L (fun b ↦ b ≤ 4)
    (exists_formGalerkin_estimates hG L hodd hL) ⟨m + 1, e, d, α, δ, hα, hδ, sources⟩

omit [CompactSpace G.carrier] in
/-- Uniform reduction in Supplement `prop:form-galerkin` for any range of enlargements,
including all natural numbers if the inputs are available on that range. The two
additional width conditions of [WL] `lem:shell-reduction` follow at the minimum rate
from `eq:data-operator-conditions`. -/
theorem exists_formGalerkin_bound_of_inputs (hG : G.LieInput) (L : ℕ) (hL : 1 ≤ L)
    (allowed : ℕ → Prop)
    (inputs : ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
        OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun b t U D ↦ allowed b → ∃ u R,
          t.HasFormGalerkinEstimates hG U D δ₀ K u R ∧
          t.HasCompressedFormSources hG U D β δ₀ K u R) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      OnLocalCubes G L m₀ e₀ d₀ α δ₀ fun b t U D ↦ allowed b →
        HasFormGalerkinBound t hG U D β (formGalerkinRate δ₀) C := by
  obtain ⟨m₀, e₀, d₀, α, δ₀, hα, hδ, inputs⟩ := inputs
  refine ⟨m₀, e₀, d₀, α, δ₀, hα, hδ, ?_⟩
  intro β hβ
  obtain ⟨K, hK, hc⟩ := inputs β hβ
  have hr : formGalerkinRate δ₀ = δ₀ / 81 := min_eq_left (by linarith [hδ.1])
  have hp : 0 < formGalerkinRate δ₀ := by rw [hr]; exact div_pos hδ.1 (by norm_num)
  have hc1 := summationC1_pos hL (α := 1 / 3)
    (δ := formGalerkinRate δ₀) (by positivity)
  refine ⟨formGalerkinConst L β (formGalerkinRate δ₀) K, ?_, ?_⟩
  · unfold formGalerkinConst
    positivity
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hlog hu hv hb
  obtain ⟨u, R, ha, hs⟩ := hc S hSL s e m b hme heM j hj hj₀ c U hm he hd ht hw hlog hu hv hb
  let T := (cubeSpec S e m b hme heM j hj c).toSeqDom
  have hTL : T.L = L := hSL
  have hRM : T.toContSeq.RM = (L : ℝ) ^ e := by
    change ((S.L ^ (e - m) * S.L ^ m : ℕ) : ℝ) = _
    rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ e), hSL, Nat.cast_pow]
  have hw' : summationR1 T.L (1 / 3) (formGalerkinRate δ₀) ≤ T.toContSeq.RM := by
    rw [hRM, hTL, hr]
    exact (le_max_right _ _).trans hw
  have hlog' : (2 + β) * log T.L ≤ 2 / 3 * formGalerkinRate δ₀ * T.toContSeq.RM := by
    rw [hRM, hTL, hr]
    have hl := log_nonneg (show (1 : ℝ) ≤ L by exact_mod_cast hL)
    linarith [mul_le_mul_of_nonneg_right hβ.2.le hl]
  rw [← hTL]
  exact formGalerkin_of_formDefect hβ hδ hK hw' hlog' ha hs

/-- **The propagators of the one-forms of two runs** (Supplement
`prop:form-galerkin`). The two additional width conditions at the minimum rate
follow from `eq:data-operator-conditions` since `δ𝓛 = δ₀`. The constant is
chosen before the local sequences, cube and configurations. We use the
enlargements `b ≤ 4` of Core `def:walk-cubes`(ii). -/
theorem exists_formGalerkin_bound (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α δ₀ : ℝ), 0 < α ∧ δ₀ ∈ Set.Ioc (0 : ℝ) 1 ∧
    ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      OnGalerkinCubes G L m₀ e₀ d₀ α δ₀ fun t U D ↦
        HasFormGalerkinBound t hG U D β (formGalerkinRate δ₀) C := by
  exact exists_formGalerkin_bound_of_inputs hG L (by omega) (fun b ↦ b ≤ 4)
    (exists_formGalerkin_inputs hG L hodd hL)

end WilsonLoop

end CoreLean
