import CoreLean.WilsonLoop.Core.HessianTranslation
import CoreLean.WilsonLoop.Core.SequenceTranslation
import CoreLean.WilsonLoop.Core.SignedPermPairTransport
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm

/-!
# The translations of a sequence transport its pairs at every configuration

Let `S` be a sequence and `θ : x ↦ x + t` a translation of the fine lattice which is an isometry of
the sequence (`SignedPerm.IsoData` for the trivial signed permutation `idPerm`).  Upstream's proof
of Core `thm:unit-lattice`(iv) transports the operators of a pair `d` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:landau-operators`) along an isometry under
conditions on the averages at the configuration (`Data.HasMeanTransports`,
`SignedPerm.averagesTransport_of_hasMeanTransports`).  For the translations no condition is
needed: the averages commute with `θ` at every configuration (`Core/AverageTranslation.lean`,
`Core/SequenceTranslation.lean`).  This file proves the remaining commutations and assembles the
transport of the pairs:

* the average `Q'` of the `0`-forms (`MultiscaleAverages.Qpcomp_translate`,
  `SequenceOperators.Qpseq_translate`);
* the second-order remainder `𝖢^{(2)}` (`PairConcrete.C2_translate`), the second derivative at `0`
  of the dimensionless forms, which commute with `θ` (`PairConcrete.remMap_translate`);
* the transport of the pairs at a configuration `U` and its translate `θU`
  (`SignedPerm.averagesTransport_translate`, `SignedPerm.dataTransport_translate`), along the
  translations of the `0`-forms, of the `1`-forms, of the functions on `𝐁` and of the functions on
  the bonds of the layers, which are upstream's transports along `idPerm`.

This is the covariance which Supplement `S-sec:symbols` ("Cosets") uses: "every operator above is
a translation-covariant function of the background".  With `PairConcrete.Data.Transport.stepG1_eq`
and its companions, the operators `G₁(U, j)`, `H₁(U, j)` and `(Q G₁ Q^*)ᴰ - 𝖺` of a step commute
with the translations which fix the configuration and the current.

## Main statements

* `CoreLean.RetainedSmallField.SignedPerm.iso0_idPerm`, `isoFormCLE_idPerm`,
  `lbTransport_idPerm_apply_lbEquiv`: upstream's transports along the translations are the plain
  translations; the weights of the layers are trivial.
* `CoreLean.MultiscaleAverages.Qpcomp_translate`, `CoreLean.SequenceOperators.Qpseq_translate`.
* `CoreLean.PairConcrete.C2_translate`.
* `CoreLean.RetainedSmallField.SignedPerm.averagesTransport_translate`,
  `CoreLean.RetainedSmallField.SignedPerm.dataTransport_translate`.

## References

* Core, `lem:average`(iv), `def:operators`, `def:relative-average-order`,
  `def:landau-operators`, `def:grid-maps`(iii), the proof of `thm:unit-lattice`(iv).
* Supplement, `S-sec:symbols`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open StraightExtension RelativeAverage Lattices SequenceIndex SequenceAverages SequenceOperators
  MultiscaleAverages RetainedSmallField SignedPerm

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The average of the `0`-forms -/

namespace MultiscaleAverages

variable (h m k : ℕ) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-- **The composite block averages commute with the translations** (`def:operators`(i)): for
translations `t_j` of the levels `j ≤ J ≤ k` with `L t_{j+1} = t_j`,
`Q'_j(θ_0U)(θ_0λ) = θ_j(Q'_j(U)λ)`, for every configuration (`QpStep_translate`,
`Mpow_translate`). -/
theorem Qpcomp_translate {J : ℕ} (hJ : J ≤ k) (t : ∀ j, Site (nn h m k j))
    (ht : ∀ j < J, up h m k j (t (j + 1)) = t j) (U : Config N (nn h m k 0))
    (lam : Form0 N (nn h m k 0)) :
    ∀ j ≤ J, Qpcomp h m k inN log (translate U (t 0)) j (fun x ↦ lam (x - t 0)) =
      fun y ↦ Qpcomp h m k inN log U j lam (y - t j)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Qpcomp_succ, Qpcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
      Qpcomp_translate hJ t ht U lam j (by omega),
      Mpow_translate h m k inN log hJ t ht U j (by omega), ← ht j (by omega)]
    exact QpStep_translate h m k (by omega) _ _ _

end MultiscaleAverages

/-! ### Upstream's transports along the translations -/

namespace RetainedSmallField.SignedPerm

/-- Upstream's transport of the `0`-forms along a translation is the translation. -/
theorem iso0_idPerm {n : ℕ} [NeZero n] (t : Site n) (l : Form0 N n) :
    idPerm.iso0 t l = fun x ↦ l (x - t) := by
  funext x
  rw [iso0, idPerm_inv]

/-- Upstream's transport of the `1`-forms along a translation is the translation, at every
configuration. -/
theorem isoFormCLE_idPerm {n : ℕ} [NeZero n] (t : Site n) (U : Config N n) :
    idPerm.isoFormCLE t U = translateForm t :=
  ContinuousLinearEquiv.ext (funext fun A ↦ isoForm_idPerm t U A)

variable {S : SeqDom} {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S J t)
include hd

/-- **A translation moves the points of `𝐁` within their level**: the image of `y` of the level
`j` is `y + t_j`, `t_j` the translation of the level `j` (`levelTrans`). -/
theorem bpEquiv_idPerm_coords (y : BPt S) :
    (idPerm.bpEquiv S hd y).1.1 = y.1.1 ∧
      crd S y.1.1 (idPerm.bpEquiv S hd y).1.2 = crd S y.1.1 y.1.2 + levelTrans S y.1.1 t := by
  refine ⟨rfl, ?_⟩
  change crd S y.1.1 (RetainedGauge.levelPoint S y.1.1
    (idPerm.apply (crd S y.1.1 y.1.2) + levelTrans S y.1.1 t)) = _
  rw [RetainedInteriorStraddling.levelCoordinates S ((hd.levB _ y.2).trans hd.le_k), idPerm_apply]

omit hd in
/-- **The weights of the layers of a translation are trivial**: `idPerm` reverses no direction. -/
theorem lbWeight_idPerm (V : ∀ j, Config N (nn (hS S) S.mT S.k j)) (c : LBond S) (X : Mat) :
    idPerm.lbWeight S V c X = X := by
  rw [lbWeight_apply]
  rfl

/-- **The transport of the layers along a translation** reads the value at the translated bond,
at every configuration of the scales: `(θ_* ν)(θ c) = ν(c)`. -/
@[simp]
theorem lbTransport_idPerm_apply_lbEquiv (V : ∀ j, Config N (nn (hS S) S.mT S.k j))
    (ν : LBond S → Mat) (c : LBond S) :
    idPerm.lbTransport S hd V ν (idPerm.lbEquiv S hd c) = ν c := by
  rw [lbTransport_apply_lbEquiv, lbWeight_idPerm]

/-- The transport of the layers along a translation does not depend on the configurations of the
scales. -/
theorem lbTransport_idPerm_eq (V V' : ∀ j, Config N (nn (hS S) S.mT S.k j)) :
    idPerm.lbTransport S hd V = idPerm.lbTransport S hd V' :=
  LinearEquiv.ext fun ν ↦ funext fun c' ↦ by
    obtain ⟨c, rfl⟩ := (idPerm.lbEquiv S hd).surjective c'
    rw [lbTransport_idPerm_apply_lbEquiv, lbTransport_idPerm_apply_lbEquiv]

end RetainedSmallField.SignedPerm

variable {S : SeqDom} {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S J t)
  (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-! ### `Q'` and `𝖢^{(2)}` -/

/-- **The average of the `0`-forms of a sequence commutes with its translations**
(`def:operators`(i)): `Q'(θU)(θλ)(θy) = Q'(U)λ(y)` at every point `y` of `𝐁`, for every
configuration (`MultiscaleAverages.Qpcomp_translate`). -/
theorem SequenceOperators.Qpseq_translate (U : Config N (SequenceAverages.N0 S))
    (lam : Form0 N (SequenceAverages.N0 S)) (y : BPt S) :
    Qpseq S inN log (translate U t) (fun x ↦ lam (x - t)) (idPerm.bpEquiv S hd y) =
      Qpseq S inN log U lam y := by
  obtain ⟨hj, hy⟩ := bpEquiv_idPerm_coords hd y
  have key := Qpcomp_translate (hS S) S.mT S.k inN log hd.le_k (fun j ↦ levelTrans S j t)
    (fun j hj ↦ up_levelTrans_of_isoData hd hj) U lam y.1.1 (hd.levB _ y.2)
  simp only [levelTrans_zero] at key
  rw [Qpseq_apply, Qpseq_apply]
  change Qpcomp (hS S) S.mT S.k inN log (translate U t) y.1.1 (fun x ↦ lam (x - t))
    (crd S y.1.1 (idPerm.bpEquiv S hd y).1.2) = _
  rw [hy, key]
  simp only [add_sub_cancel_right]

/-- **The second-order remainder of a sequence commutes with its translations**
(`def:landau-operators`(iii), `def:relative-average-order`): `𝖢^{(2)}(θU)(θA₁, θA₂)(θc) =
𝖢^{(2)}(U)(A₁, A₂)(c)`, for every configuration: the dimensionless forms commute with `θ`
(`PairConcrete.remMap_translate`), and so do their second derivatives at `0`
(`ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp`). -/
theorem PairConcrete.C2_translate (U : Config N (SequenceAverages.N0 S))
    (A₁ A₂ : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    C2 S inN log (translate U t) (translateForm t A₁) (translateForm t A₂)
        (idPerm.lbEquiv S hd c) =
      C2 S inN log U A₁ A₂ c := by
  have e := ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp (translateForm t)
    (ContinuousLinearEquiv.refl ℂ Mat) (f := remMap S inN log U c)
    (g := remMap S inN log (translate U t) (idPerm.lbEquiv S hd c))
    (Filter.Eventually.of_forall fun A ↦ remMap_translate hd inN log U c A) (x := 0) A₁ A₂
  rw [map_zero, ContinuousLinearEquiv.refl_apply] at e
  simp only [C2, LinearMap.mk₂_apply]
  rw [e]
  rfl

/-! ### The compression of the `1`-forms -/

/-- **The compression of the `1`-forms commutes with the translations which preserve `Ω_D`**:
`π_D θA = θ π_D A`. -/
theorem SequenceOperators.piF1_translateForm {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}
    [NeZero n] (t : Site n) {D : Set (Site n)} (hD : ∀ x, x ∈ D ↔ x + t ∈ D) (A : Form1 N n) :
    piF1 hG D (translateForm t A) = translateForm t (piF1 hG D A) := by
  funext μ x
  have hb : x ∈ bondsOf D μ ↔ x - t ∈ bondsOf D μ := by
    change (x ∈ D ∧ x + unit n μ ∈ D) ↔ (x - t ∈ D ∧ x - t + unit n μ ∈ D)
    rw [hD (x - t), hD (x - t + unit n μ), sub_add_cancel,
      show x - t + unit n μ + t = x + unit n μ by abel]
  simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, translateForm_apply]
  by_cases hx : x ∈ bondsOf D μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hb.1 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hb.2 hx)]

/-! ### The transport of the pairs -/

namespace RetainedSmallField.SignedPerm

/-- **The averages of two pairs at `U` and at its translate are intertwined by the translations**
(Core `def:operators`, `def:landau-operators`(iii), `lem:average`(iv), `def:grid-maps`(iii)): for
pairs `d`, `d'` with the same averages (`inN`, `log`) and configurations `U` and `θU`, the
translations of the `0`-forms, of the `1`-forms, of the functions on `𝐁` and of the functions on
the bonds of the layers (upstream's transports along `idPerm`, at any configurations `V_j` of the
scales) intertwine `Q'`, `Q` and `𝖢^{(2)}` at `d` and `d'`, at every configuration
(`SequenceOperators.Qpseq_translate`, `SequenceAverages.Qseq_translate`,
`PairConcrete.C2_translate`).  Unlike `averagesTransport_of_hasMeanTransports`, no condition on
the averages is needed. -/
theorem averagesTransport_translate {d d' : PairConcrete.Data S N} (hin : d'.inN = d.inN)
    (hlog : d'.log = d.log) (hU' : d'.U = translate d.U t)
    (V : ∀ j, Config N (nn (hS S) S.mT S.k j)) :
    d.AveragesTransport d' (idPerm.iso0LE t) (translateForm t).toLinearEquiv
      (idPerm.isoBLE S hd) (idPerm.lbTransport S hd V) := by
  obtain ⟨inN, log, U, J₀, aa, Ω⟩ := d
  obtain ⟨inN', log', U', J₀', aa', Ω'⟩ := d'
  simp only at hin hlog hU' ⊢
  subst hin hlog hU'
  refine ⟨fun lam ↦ funext fun y' ↦ ?_, fun A ↦ funext fun c' ↦ ?_,
    fun A₁ A₂ ↦ funext fun c' ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (idPerm.bpEquiv S hd).surjective y'
    rw [iso0LE_apply, iso0_idPerm, Qpseq_translate hd, isoBLE_apply, isoB_img]
  · obtain ⟨c, rfl⟩ := (idPerm.lbEquiv S hd).surjective c'
    rw [lbTransport_idPerm_apply_lbEquiv]
    exact SequenceAverages.Qseq_translate hd _ _ U A c
  · obtain ⟨c, rfl⟩ := (idPerm.lbEquiv S hd).surjective c'
    rw [lbTransport_idPerm_apply_lbEquiv]
    exact PairConcrete.C2_translate hd _ _ U A₁ A₂ c

/-- **The translations transport the inputs of the operators of the pairs at every configuration**
(Core `def:landau-operators`, `def:grid-maps`(iii), the proof of `thm:unit-lattice`(iv)(b); the
covariance of Supplement `S-sec:symbols`, "Cosets"): for pairs `d`, `d'` with the same averages,
the configurations `U` and `θU`, the currents `J` and `θJ`, the same constant `𝖺` and the same
domain `Ω_D`, preserved by `θ`, the translations of the `0`-forms, of the `1`-forms, of the
functions on `𝐁` and of the functions on the bonds of the layers intertwine the inputs of the
operators at `d` and `d'`.  Unlike `SignedPerm.dataTransport`, the configuration is arbitrary:
the averages commute with `θ` at every configuration (`averagesTransport_translate`), the
compressions commute with `θ` (`SequenceOperators.piF1_translateForm`), and so does the Hessian
(`WilsonLoop.hessLin_translate`). -/
theorem dataTransport_translate [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {d d' : PairConcrete.Data S N} (hin : d'.inN = d.inN) (hlog : d'.log = d.log)
    (hU' : d'.U = translate d.U t) (hJ : d'.J = translateForm t d.J) (haa : d'.aa = d.aa)
    (hΩ : d'.ΩD = d.ΩD) (hD : ∀ x, x ∈ d.ΩD ↔ x + t ∈ d.ΩD)
    (V : ∀ j, Config N (nn (hS S) S.mT S.k j)) :
    d.Transport hG d' (idPerm.iso0LE t) (translateForm t).toLinearEquiv (idPerm.isoBLE S hd)
      (idPerm.lbTransport S hd V) := by
  have hD' : ∀ x, x ∈ d.ΩD ↔ idPerm.apply x + t ∈ d.ΩD := fun x ↦ by rw [idPerm_apply]; exact hD x
  have hU'' : d'.U = idPerm.config t d.U := hU'.trans (idPerm_config_eq_translate t d.U).symm
  have e₁ : ∀ A, translateForm t A = RetainedUnit.isoForm idPerm t d.U A := fun A ↦
    (isoForm_idPerm t d.U A).symm
  exact
  { toAveragesTransport := averagesTransport_translate hd hin hlog hU' V
    pairForm0_map := idPerm.pairForm0_iso0 t (PairConcrete.aC S)
    pairForm1_map := fun A B ↦ by
      simp only [ContinuousLinearEquiv.coe_toLinearEquiv, e₁]
      exact idPerm.pairForm1_isoForm t d.U (PairConcrete.aC S) A B
    pairB_map := idPerm.pairB_isoB S hd
    pairLB_map := idPerm.pairLB_lbTransport hd V
    piF0_map := fun l ↦ by
      rw [hΩ]
      exact idPerm.piF0_iso0 hG t d.ΩD hD' l
    piF1_map := fun A ↦ by
      rw [hΩ]
      exact piF1_translateForm hG t hD A
    piB_map := idPerm.piFun_isoB S hd hG
    piL_map := fun ν ↦ funext fun c' ↦ by
      obtain ⟨c, rfl⟩ := (idPerm.lbEquiv S hd).surjective c'
      simp only [piFun, LinearMap.coe_mk, AddHom.coe_mk, lbTransport_idPerm_apply_lbEquiv]
    D0L_map := fun l ↦ by
      simp only [ContinuousLinearEquiv.coe_toLinearEquiv, e₁]
      rw [hU'']
      exact idPerm.D0_config (PairConcrete.aC S) t d.U l
    defect1_map := fun l B ↦ by
      simp only [ContinuousLinearEquiv.coe_toLinearEquiv, e₁]
      rw [hU'']
      exact idPerm.defect1_config t d.U l B
    defect3_map := fun l l' ↦ by
      simp only [ContinuousLinearEquiv.coe_toLinearEquiv, e₁]
      rw [hU'']
      exact idPerm.defect3s_config (PairConcrete.aC S) (PairConcrete.aC_ne S) t d.U l l'
    hess_map := fun A ↦ by
      simp only [ContinuousLinearEquiv.coe_toLinearEquiv]
      rw [hU', hΩ, WilsonLoop.hessLin_translate, piF1_translateForm hG t hD]
    J_eq := hJ
    weightB_map := fun μ ↦ by
      rw [haa]
      exact idPerm.isoB_mulW S hd _ (fun _ ↦ rfl) μ
    constraintMul_map := fun ν ↦ by
      rw [PairConcrete.constraintMul, PairConcrete.constraintMul, haa]
      exact idPerm.mulW_lbTransport S hd V _ (fun _ ↦ rfl) ν }

end RetainedSmallField.SignedPerm

end CoreLean
