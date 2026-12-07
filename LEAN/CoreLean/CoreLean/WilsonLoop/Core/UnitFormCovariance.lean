import CoreLean.WilsonLoop.Core.PairOperatorsCovariance
import CoreLean.WilsonLoop.Core.UnitCovariance
import CoreLean.WilsonLoop.Core.UnitMapsCovariance

/-!
# Gauge covariance of the form of the unit lattice, `Γ_T` and `C^{(n)}`: `thm:unit-lattice`(iv)

The proof of `thm:unit-lattice`(iv) in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) reads:
the operators `G'`, `R`, `G`, `Δ'_π`, `Δ^{(2)}`, `G_1`, `H_1` and `(Q G_1 Q^*)^{-1}` at the
transformed pair are the conjugates of those at the pair (`thm:propagators`(iii) and the
definitions), and so is the current; the average `V^{(n)}` is transformed by the values of `u` at
the points of `T^{(n)}` (`lem:average`(iii)); `Q̃`, `C̃`, `h` and `C` are covariant and `𝐆^{(2)}` is
invariant (`lem:unit-maps`(iv), the remark after `def:unit-form`); "so the kernels are conjugated
as stated".  This file assembles that argument for the form of the unit lattice of any data
(`UnitFormData`), at the pairs at which the transports read by the form are means
(`UnitFormData.HasMeanTransports`), and derives the covariance of the operator `Γ_T` and of the
covariance `C^{(n)}` on the functions on every set of bonds.

## Main definitions

* `CoreLean.WilsonLoop.UnitFormData.gauge d u`: the data at the transformed pair.
* `CoreLean.WilsonLoop.UnitFormData.siteGauge d u`: the values of `u` at the sites of `T^{(n)}`,
  a gauge transformation of the unit lattice.

## Main statements

* `CoreLean.WilsonLoop.UnitFormData.config_gauge`, `UnitFormData.embed_siteGauge`: the average and
  the functions on the layers are covariant.
* `CoreLean.WilsonLoop.unitForm_gauge`: `Δ^{(n)}` at `(U^u, Ad_u J)` and `(Ad_v B, Ad_v B')` is
  `Δ^{(n)}` at `(U, J)` and `(B, B')`, `v` the values of `u` at the sites of `T^{(n)}`.
* `CoreLean.WilsonLoop.unitGamma_gauge`, `unitCovariance_gauge`: `Γ'_T Ad_v = Ad_v Γ_T` and
  `C'^{(n)} Ad_v = Ad_v C^{(n)}` on the functions on every set `T` of bonds.

## Implementation notes

* **The hypotheses.**  The gauge transformation takes its values in `G`, as in the Core; the data
  satisfy `UnitFormData.HasMeanTransports` at the pair, and nothing is asked at the transformed
  pair: the covariance is proved from the pair.  (The condition is expected to be gauge invariant,
  the transports being conjugated at their two ends; this is not proved here.)  It is the Core's
  "pair at which the operators [...] exist" of `def:unit-form`: the transports are the only objects
  of the form whose total definitions involve a choice depending on the pair.
* **The operators of the pair.**  The covariance of `H_1` and `(Q G_1 Q^*)^{-1} - 𝖺`
  (`PairConcrete.Data.H1_gauge`, `PairConcrete.Data.blockOperator_gauge`) is
  `Core/PairOperatorsCovariance.lean`, from that of the averages,
  `Core/SequenceAveragesCovariance.lean`.
* **Unfolding.**  The operators `H_1` and `(Q G_1 Q^*)^{-1} - 𝖺` are made locally irreducible in
  the proofs of the covariance of the first two terms of the form: the unifier otherwise unfolds
  them when it compares the data at the transformed pair with the transformed pair of the data.
* **`Γ_T` and `C^{(n)}`** are the operator and the inverse of the real quadratic form
  `B̃ ↦ Re ⟨C B̃, Δ^{(n)} C B̃⟩`; the adjoint action `lieAd` is an isometry of the pairing which
  carries the form at the pair to the form at the transformed pair, so that the operators and the
  inverses are conjugated (`formOperator_map`, `formCovariance_map`), with no positivity.

## References

* Core, `thm:unit-lattice`(iv) and its proof, `def:unit-form`, `lem:average`(iii),
  `thm:propagators`(iii), `def:landau-operators`, `lem:unit-maps`(iv), `eq:current-covariance`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices SequenceIndex SequenceAverages

/-- **The pairing of the functions on the bonds of the layers is invariant** under the
conjugation by the values of a gauge transformation at the bonds (`SFCov.wpair_Ad`). -/
theorem SequenceIndex.pairLB_Ad {S : SeqDom} (u : Site (SequenceAverages.N0 S) → GLN)
    (μ μ' : LBond S → Mat) :
    pairLB S N (fun c ↦ Ad (SFCov.uC S u c) (μ c)) (fun c ↦ Ad (SFCov.uC S u c) (μ' c)) =
      pairLB S N μ μ' :=
  SFCov.wpair_Ad _ _ _ _

namespace WilsonLoop

open GaugeGroup PairConcrete ConcretePairing

/-! ### The data at the transformed pair -/

namespace UnitFormData

variable {L m : ℕ}

/-- **The data of the form at the transformed pair `(U^u, Ad_u J)`** (Core, `thm:unit-lattice`(iv)):
the same sequence, averages, constant, scale and sets. -/
@[simps -fullyApplied]
def gauge (d : UnitFormData N L m) (u : Site (SequenceAverages.N0 d.S) → GLN) :
    UnitFormData N L m :=
  { d with U := d.U.gauge u, J := AdF1 u d.J }

/-- **The values of a gauge transformation of `T^{(0)}` at the sites of `T^{(n)}`**, a gauge
transformation of the unit lattice: at `x` the value of `u` at the fine site `L^n x`
(upstream's `SFCov.ups`). -/
def siteGauge (d : UnitFormData N L m) (u : Site (SequenceAverages.N0 d.S) → GLN) :
    Site (L * m) → GLN :=
  fun x ↦ u (SFCov.ups (hS d.S) d.S.mT d.S.k d.n (x.cast d.nn_eq.symm))

/-- The value of `UnitFormData.siteGauge d u` at `x` is that of `u` at the fine site `L^n x`. -/
@[simp]
theorem siteGauge_apply (d : UnitFormData N L m) (u : Site (SequenceAverages.N0 d.S) → GLN)
    (x : Site (L * m)) :
    d.siteGauge u x = u (SFCov.ups (hS d.S) d.S.mT d.S.k d.n (x.cast d.nn_eq.symm)) :=
  rfl

variable {d : UnitFormData N L m}
  {u : Site (SequenceAverages.N0 d.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- If `u` takes its values in `G`, so does `UnitFormData.siteGauge d u`. -/
theorem siteGauge_mem {G : GaugeGroup N} (hu : ∀ x, u x ∈ G.carrier) (x : Site (L * m)) :
    d.siteGauge u x ∈ G.carrier :=
  hu _

/-- The pair of the transformed data is the transformed pair. -/
@[simp]
theorem pair_gauge : (d.gauge u).pair = d.pair.gauge u :=
  rfl

/-- The functions on the layers do not depend on the pair. -/
@[simp]
theorem embed_gauge : (d.gauge u).embed = d.embed :=
  rfl

/-- **The average `V^{(n)}` is transformed by the values of `u` at the sites of `T^{(n)}`** (Core,
the proof of `thm:unit-lattice`(iv), `lem:average`(iii)), for `u` with values in `G`. -/
theorem config_gauge {G : GaugeGroup N} (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k) :
    (d.gauge u).config = d.config.gauge (d.siteGauge u) := by
  change (MultiscaleAverages.Mpow (hS d.S) d.S.mT d.S.k (Average.InBall d.r) Average.logU
    (d.U.gauge u) d.n).cast d.nn_eq = _
  rw [MultiscaleAverages.Mpow_inBall_gauge _ hu _ hn, Config.cast_gauge]
  rfl

/-- **The functions on the layers are covariant**: the function on the bonds of the layers of
`Ad_v B`, `v` the values of `u` at the sites of `T^{(n)}`, is `Ad_{u_c}` of that of `B`,
`u_c = u(L^{j(c)} c_-)`. -/
theorem embed_siteGauge (B : Form1 N (L * m)) :
    d.embed (AdF1 (d.siteGauge u) B) = fun c ↦ Ad (SFCov.uC d.S u c) (d.embed B c) := by
  funext c
  obtain ⟨⟨j, y, μ⟩, hc⟩ := c
  by_cases hj : j = d.n
  · subst hj
    rw [embed, layerEmbed_apply_of_scale_eq (c := ⟨(d.n, y, μ), hc⟩) _ rfl,
      layerEmbed_apply_of_scale_eq (c := ⟨(d.n, y, μ), hc⟩) _ rfl]
    simp only [AdF1, siteGauge, Site.cast_symm_cast, Ad_smul]
    rfl
  · rw [embed, layerEmbed_apply_of_scale_ne (c := ⟨(j, y, μ), hc⟩) _ hj,
      layerEmbed_apply_of_scale_ne (c := ⟨(j, y, μ), hc⟩) _ hj]
    simp [Ad]

end UnitFormData

/-! ### The covariance of the form -/

section Form

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  {d : UnitFormData N L m}
  {u : Site (SequenceAverages.N0 d.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

section Operators

/- The operators of the pair are compared through their arguments, not unfolded. -/
attribute [local irreducible] H1 blockOperator

/-- **Covariance of the first term of `eq:unit-form`**. -/
theorem unitFormBlock_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (B B' : Form1 N (L * m)) :
    unitFormBlock hG (d.gauge u) (AdF1 (d.siteGauge u) B) (AdF1 (d.siteGauge u) B') =
      unitFormBlock hG d B B' := by
  change pairLB d.S N (d.embed (AdF1 (d.siteGauge u) B))
    (blockOperator hG d.S (d.pair.gauge u) (d.embed (AdF1 (d.siteGauge u) B'))) =
      pairLB d.S N (d.embed B) (blockOperator hG d.S d.pair (d.embed B'))
  rw [UnitFormData.embed_siteGauge, UnitFormData.embed_siteGauge,
    Data.blockOperator_gauge hG hd.pair Average.inBall_conj_of_mem
      (fun g _ W _ ↦ Average.logU_conj g W) hu,
    SequenceIndex.pairLB_Ad]

/-- **Covariance of the second term of `eq:unit-form`**. -/
theorem unitFormCurrent_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (B B' : Form1 N (L * m)) :
    unitFormCurrent hG (d.gauge u) (AdF1 (d.siteGauge u) B) (AdF1 (d.siteGauge u) B') =
      unitFormCurrent hG d B B' := by
  have hv := UnitFormData.siteGauge_mem (d := d) hu
  have hC2 : unitC2Bilin d.r L (d.config.gauge (d.siteGauge u)) (AdF1 (d.siteGauge u) B)
      (AdF1 (d.siteGauge u) B') =
      RelativeAverage.AdF (d.siteGauge u ∘ scaleSite L) (unitC2Bilin d.r L d.config B B') := by
    funext μ y
    exact unitC2Bilin_gauge _ _ B B' μ y (hv _)
  rw [unitFormCurrent_apply, unitFormCurrent_apply]
  change pairForm1 (aC d.S) (H1 d.S hG (d.pair.gauge u) (d.embed (unitH d.r L (d.gauge u).config
    d.sets.coarse (unitC2Bilin d.r L (d.gauge u).config (AdF1 (d.siteGauge u) B)
      (AdF1 (d.siteGauge u) B'))))) (AdF1 u d.J) = _
  rw [UnitFormData.config_gauge hu hn, hC2, unitH_gauge _ _ _ (fun c _ ↦ hv _),
    RelativeAverage.AdF_eq_AdF1, UnitFormData.embed_siteGauge,
    Data.H1_gauge hG hd.pair Average.inBall_conj_of_mem (fun g _ W _ ↦ Average.logU_conj g W) hu,
    RetainedVariational.pairForm1_gauge]

end Operators

omit [NeZero N] in
/-- **Invariance of the third term of `eq:unit-form`**, `𝐆^{(2)}` (`unitGaugeForm_gauge`). -/
theorem unitGaugeForm_config_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (B B' : Form1 N (L * m)) :
    unitGaugeForm L (d.gauge u).config d.gaugeSites (AdF1 (d.siteGauge u) B)
        (AdF1 (d.siteGauge u) B') =
      unitGaugeForm L d.config d.gaugeSites B B' := by
  rw [UnitFormData.config_gauge hu hn]
  exact unitGaugeForm_gauge hd.gaugeSites _ (fun _ _ ↦ UnitFormData.siteGauge_mem hu _) B B'

/-- **`thm:unit-lattice`(iv) for the form**: at a pair at which the transports read by the form
are means (`UnitFormData.HasMeanTransports`), under a gauge transformation `u` of `T^{(0)}` with
values in `G`, `Δ^{(n)}_{(U^u, Ad_u J)}(Ad_v B, Ad_v B') = Δ^{(n)}_{(U, J)}(B, B')`, `v` the
values of `u` at the sites of `T^{(n)}` (`UnitFormData.siteGauge`). -/
theorem unitForm_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (B B' : Form1 N (L * m)) :
    unitForm hG (d.gauge u) (AdF1 (d.siteGauge u) B) (AdF1 (d.siteGauge u) B') =
      unitForm hG d B B' := by
  have hsum : ∀ B B' : Form1 N (L * m),
      unitFormSum hG (d.gauge u) (AdF1 (d.siteGauge u) B) (AdF1 (d.siteGauge u) B') =
        unitFormSum hG d B B' := fun B B' ↦ by
    simp only [unitFormSum, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      unitFormBlock_gauge hG hd hu, unitFormCurrent_gauge hG hd hu hn,
      UnitFormData.gauge_gaugeSites, unitGaugeForm_config_gauge hd hu hn]
  rw [unitForm_apply, unitForm_apply, hsum, hsum]

omit [NeZero N] in
/-- **Covariance of the projection `C` of the data** (`unitProj_gauge`). -/
theorem UnitFormData.proj_gauge (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k)
    (B : Form1 N (L * m)) :
    (d.gauge u).proj (AdF1 (d.siteGauge u) B) = AdF1 (d.siteGauge u) (d.proj B) := by
  rw [proj_apply, proj_apply, config_gauge hu hn, gauge_sets, gauge_r]
  exact unitProj_gauge _ _ _ (fun _ ↦ siteGauge_mem hu _) B

/-- **Invariance of the real form `B̃ ↦ Re ⟨C B̃, Δ^{(n)} C B̃⟩`** under the adjoint action on the
functions on `T` with values in `𝔤`. -/
theorem unitRealForm_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (T : Finset (Fin 4 × Site (L * m))) (B : T → LieSpace hG) :
    unitRealForm hG (d.gauge u) T (lieAd hG T (UnitFormData.siteGauge_mem hu) B) =
      unitRealForm hG d T B := by
  rw [unitRealForm_apply, unitRealForm_apply, lieForm_lieAd, UnitFormData.proj_gauge hu hn,
    unitForm_gauge hG hd hu hn]

/-- **`thm:unit-lattice`(iv) for `Γ_T`**: `Γ'_T Ad_v = Ad_v Γ_T` on the functions on every set `T`
of bonds with values in `𝔤`. -/
theorem unitGamma_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (T : Finset (Fin 4 × Site (L * m))) (B : T → LieSpace hG) :
    unitGamma hG (d.gauge u) T (lieAd hG T (UnitFormData.siteGauge_mem hu) B) =
      lieAd hG T (UnitFormData.siteGauge_mem hu) (unitGamma hG d T B) :=
  formOperator_map _ fluctPairing_lieAd (unitRealForm_gauge hG hd hu hn T) B

/-- **`thm:unit-lattice`(iv) for the covariance**: `C'^{(n)} Ad_v = Ad_v C^{(n)}` on the functions
on every set `T` of bonds with values in `𝔤` (`C^{(n)}(Λ)` for `T = 𝖻^*(Λ)`). -/
theorem unitCovariance_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (T : Finset (Fin 4 × Site (L * m))) (B : T → LieSpace hG) :
    unitCovariance hG (d.gauge u) T (lieAd hG T (UnitFormData.siteGauge_mem hu) B) =
      lieAd hG T (UnitFormData.siteGauge_mem hu) (unitCovariance hG d T B) :=
  formCovariance_map _ fluctPairing_lieAd (unitRealForm_gauge hG hd hu hn T) B

end Form

end WilsonLoop

end CoreLean
