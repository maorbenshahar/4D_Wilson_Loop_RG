module

public import CoreLean.WilsonLoop.Core.ConstructionClassMinimiser
public import CoreLean.WilsonLoop.Core.LayerDeviation
public import CoreLean.WilsonLoop.Core.StepClass

/-!
# The bases of the minimisers as roots of a frame

Core `def:evaluation-pairs`(i): the base of a minimiser root is a gauge field which is critical for
a sequence of domains on a support, with plaquettes of at most `α_l(a₀/a_l)²` in its domains.  The
classes of the densities of a run are built from the roots `StepFrame.roots`, the critical fields
with the bounds `Φ.αr`.  A base whose bounds `α_l` are at most those of the frame is such a root,
for every label below its sequence.

The bounds of `def:evaluation-pairs`(i) are `α_l ≤ K_b ε̄_l` with the factor `ε̄_l` of
`eq:cascade-factor`, which exceeds the threshold `ε_l` by powers of `log ĝ_l^{-2}`.  The comparison
with `Φ.αr` is therefore a condition on the frame.

## Main statements

* `DomainSeq.isLayerCritical`: a stationary field on a support is `IsLayerCritical`, and
  `IsLayerCritical.reblock` passes to a smaller block size.
* `MinimiserRoot.IsAdmissible.exists_selfRoot_mem_roots`: the base of an admissible minimiser root
  is a root of a frame, on its support.

## References

Core `def:evaluation-pairs`(i), `prop:lower-scale-chain`, `thm:minimiser` (the first remark).
-/

@[expose] public section

noncomputable section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom _root_.CoreLean.RetainedVariational SequenceAverages

variable {N : ℕ} {G : GaugeGroup N}

/-- **A stationary field is critical in the layers** (Core `def:evaluation-pairs`(i)): a gauge field
which is stationary on a support `W` with upstream's collar, with plaquettes of at most
`α_l(a₀/a_l)²` in `W ∩ Ω_l`, `l ≤ m`. -/
theorem DomainSeq.isLayerCritical {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) {hG : G.LieInput} {W : Finset (Site S.size)} {U : GField G S.size}
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hcrit : IsStationary D W hG (SupportField.restrict W U)) {α : ℕ → ℝ} {m : ℕ} (hm : m ≤ S.k)
    (hα : ∀ l ≤ m, 0 ≤ α l) (hp : ∀ l ≤ m, ∀ p ∈ plaquettesIn (W ∩ D.Ω l),
      (plaqDev U p : ℝ) ≤ α l * (S.spacing 0 / S.spacing l) ^ 2) :
    IsLayerCritical hG D.toSeqDom α m (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      (U.toConfig.cast D.size_eq_N0) where
  le := hm
  collar := hW
  real μ x := by
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    rw [Config.cast_apply_cast]
    exact (U μ x).2
  plaq l hl μ ν x hx := by
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    have key {y : Site S.size} (hy : Site.cast D.size_eq_N0 y ∈
        Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) ∩ D.toSeqDom.toDomSeq.Ω l) :
        y ∈ W ∩ D.Ω l := by
      refine mem_inter.2 ⟨?_, ?_⟩
      · obtain ⟨z, hz, h⟩ := hy.1
        rwa [← Site.cast_injective D.size_eq_N0 h]
      · simpa using D.ef_mem_toSeqDom_Ω.1 hy.2
    have hc : plaqCorners x μ ν ⊆ W ∩ D.Ω l := by
      obtain ⟨h₀, h₁, h₂, h₃⟩ := hx
      simp only [← Site.cast_add_unit] at h₁ h₂ h₃
      simp only [plaqCorners, insert_subset_iff, singleton_subset_iff]
      exact ⟨key h₀, key h₁, key h₂, key h₃⟩
    have h := plaqDev_le_of_forall_mem_plaquettesIn
      (mul_nonneg (hα l hl) (sq_nonneg _)) (hp l hl) hc
    rw [← plaqDev_cast_apply_cast D.size_eq_N0] at h
    rw [DomainSeq.a0_toSeqDom, DomainSeq.sp_toSeqDom, ← GField.toConfig_cast]
    exact h
  crit := by
    rw [← SupportField.toSupported_restrict]
    exact hcrit

/-- **The critical fields of a sequence are those of the sequence with a smaller block size** (Core,
the first remark after `thm:minimiser`): the conditions read the domains of the sequence, not its
block size and separation. -/
theorem IsLayerCritical.reblock {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} {hG : G.LieInput} {α : ℕ → ℝ} {m : ℕ}
    {W : Set (Site (SequenceAverages.N0 D.toSeqDom))}
    {U : Config N (SequenceAverages.N0 D.toSeqDom)} (h : IsLayerCritical hG D.toSeqDom α m W U)
    {e' : ℕ} (he' : e' ≤ e) [NeZero (R * S.L ^ (e - e'))] :
    IsLayerCritical hG (D.reblock e' he').toSeqDom α m W U :=
  ⟨h.le, h.collar, h.real, h.plaq, h.crit⟩

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {𝓐 : ConstructionNumbers C G}
  {R : ℕ} [NeZero R] {d : MinimiserRoot 𝓐 R} {n j m : ℕ} {ℓ : Label C n} {X : Finset (Site C.size)}

/-- **The base of a minimiser root is a root of a frame** (Core `def:evaluation-pairs`(i),
`prop:lower-scale-chain`), if its plaquette bounds are at most those of the frame: there is a
configuration with values in `G` which agrees with the base on the support and which, with its
current, is a root of the frame for every nested sequence of domains below that of the minimiser and
every set in the support.  It is the base itself, or the identity if the base is the identity on the
support. -/
theorem MinimiserRoot.IsAdmissible.exists_selfRoot_mem_roots (hd : d.IsAdmissible ℓ j X)
    (Φ : StepFrame C G) (hm : m ≤ C.k) (hM : 1 ≤ C.eM)
    (hα₀ : ∀ l ≤ m, 0 ≤ Φ.αr l) (hα : ∀ l ≤ m, d.α l ≤ Φ.αr l) :
    ∃ U : Config N C.size, (∀ μ x, U μ x ∈ G.carrier) ∧ EqOnBondsIn d.W.sites U d.U.toConfig ∧
      ∀ {Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
        {Y : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}, Ω 0 = Set.univ →
        (∀ i < m, Ω (i + 1) ⊆ Ω i) → (∀ l ≤ m, Ω l ⊆ C.toTorus (d.D.Ω l)) →
        Y ⊆ C.toTorus d.W.sites →
        selfRoot Φ.c.hG Φ.D₀.toSeqDom m Ω Y (U.cast Φ.D₀.size_eq_N0) ∈ Φ.roots := by
  by_cases h₁ : SupportField.restrict d.W.sites d.U = 1
  · refine ⟨1, fun _ _ ↦ G.carrier.one_mem, fun b hb ↦ ?_, fun h0 hanti _ _ ↦
      ⟨m, _, _, _, rfl, h0, hanti, .inl ⟨hm, Config.cast_one _⟩⟩⟩
    exact (congrArg Subtype.val (congrFun h₁ ⟨b, hb⟩)).symm
  have he := hd.large h₁
  have : NeZero (R * C.L ^ (d.e - C.eM)) :=
    ⟨mul_ne_zero (NeZero.ne R) (pow_pos C.L_pos _).ne'⟩
  have hf := 𝓐.K.fits_of_le rfl 𝓐.boundary.heMc 𝓐.compatible.R₂_mul_M₁_le (NeZero.pos R)
    hd.block d.D
  have hc := (d.D.isLayerCritical (d.W.supportCollar hf.two_le_R₂_mul) hd.critical hm hα₀
    (fun l hl p hp ↦ (hd.plaquettes l (hl.trans hm) p hp).trans
      (mul_le_mul_of_nonneg_right (hα l hl) (sq_nonneg _)))).reblock he
  refine ⟨d.U.toConfig, fun μ x ↦ (d.U μ x).2, fun _ _ ↦ rfl, fun {Ω Y} h0 hanti hΩ hY ↦
    ⟨m, Ω, Y, _, rfl, h0, hanti, .inr ⟨R * C.L ^ (d.e - C.eM), NeZero.one_le,
      (d.D.reblock C.eM he).toSeqDom.Ω, (d.D.reblock C.eM he).toSeqDom.Ω_zero,
      (d.D.reblock C.eM he).toSeqDom.Ω_succ, (d.D.reblock C.eM he).toSeqDom.Ω_top,
      (d.D.reblock C.eM he).toSeqDom.cubes, (d.D.reblock C.eM he).toSeqDom.sep, ?_, hΩ, _, hc,
      fun x hx ↦ ?_⟩⟩⟩
  · have h₂ : 27 ≤ R * C.L ^ (d.e - C.eM) :=
      hd.separation.trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
    exact (Nat.mul_le_mul_right _ (by norm_num)).trans
      (Nat.mul_le_mul h₂ (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hM) _))
  · have h₂ := Φ.D₀.ef_preimage_toTorus d.W.sites
    exact h₂.subset (hY hx)

end CoreLean.WilsonLoop

end
