module

public import CoreLean.WilsonLoop.Core.CurlAverage
public import CoreLean.WilsonLoop.Core.ParameterFamilyFields
public import CoreLean.WilsonLoop.Core.StraightFaceLift
public import CoreLean.WilsonLoop.Core.TwoLocalSequences
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage

/-!
# A step of two runs

Run B has one more scale than run A. Both make the step from `a_n` to `a_{n+1}` in the torus
setting, at corresponding quadruples, with the operators with parameters of their walk families.

## Main definitions

* `firstQ2`, `firstFormLift`, `firstFormLiftT`: the maps `Q^{(2)}_1`, `𝓛` and `𝓛ᵀ` between the
  finest lattices of the two runs.
* `SeqDom.IsLocalShift.sourceMap`, `quadMap`, `rowMap`: the map `Π` on sources in divergence form,
  on quadruples, and on the data of the layers.
* `AreCloseFamiliesAt`: the closeness of two families of walk terms at corresponding quadruples.
* `TwoRunNumbers`: the numbers on which the constants of the comparison depend.
* `TwoRunStep`: a step of two runs.
* `TwoRunStep.IsParameter`: the centres and the parameters of a step.

## Main statements

* `SeqDom.IsLocalShift.sourceMap_one_form`: `Π(0, 0, p') = (0, 0, 𝓛ᵀ p')`.
* `TwoRunStep.average_eq`: `M^{n+1}(U^B) = M^n(Ũ)`.

## Implementation notes

* **The set `Y`.**  The source fixes the set `σ` and has the quadruples on `Y(σ)`.  Here they are
  on a set `Y`, and the centres and parameters are those with `Y(σ) ⊆ Y`.  The source's setting is
  `Y = Y(σ)`, and `prop:two-run-remainder` asks for all centres and parameters in one `Y`.
* **The operators** are those of two families `ParameterFamilies`, at the exponents `β` for run A
  and `β₀` for run B.  A triple with (T1)-(T3) does not determine its operators, so the closeness of
  the families (the conclusion of `prop:two-run-families-second`) is a field.  So are (T1)-(T3) at
  both exponents (Core `def:operator-triple`).
* **Curvature.**  The only condition on the curvature of `U^B` is its size (`curvature`).

## References

* Supplement `def:two-run-step`, `def:two-run-families`, `prop:two-run-families-second`,
  `eq:divergence-source-map`, `eq:two-form-average`, `lem:form-lift`(iv).
* Core `def:parameter-operators`, `prop:parameter-field`, `def:operator-triple`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open ConcretePairing

variable {N : ℕ}

/-! ### The maps between the finest lattices of the two runs -/

namespace MultiscaleAverages

variable {h m k : ℕ}

/-- **`Q^{(2)}_1`**, the average of a `2`-form from `T^{(-1)}` to `T^{(0)}` (Supplement
`eq:two-form-average`). -/
def firstQ2 (U : Config N (nn h m (k + 1) 0)) (F : Form2 N (nn h m (k + 1) 0)) :
    Form2 N (nn h m k 0) :=
  fun μ ν ↦ Form0.castₗ (nn_succ_succ h m k 0) (Q2step h m (k + 1) 0 U F μ ν)

/-- **The torus lift `𝓛`** of `1`-forms from `T^{(0)}` to `T^{(-1)}` (Supplement
`lem:form-lift`(iv)). -/
def firstFormLift (U : Config N (nn h m (k + 1) 0)) :
    Form1 N (nn h m k 0) →ₗ[ℂ] Form1 N (nn h m (k + 1) 0) :=
  straightLift U (Nat.succ_pos k) ⊤ ∘ₗ (Form1.castₗ (nn_succ_succ h m k 0)).symm.toLinearMap

/-- **The transpose `𝓛ᵀ`** of the torus lift, for the pairings of the two lattices with the weights
`1` and `L⁴` (Supplement `def:two-local-sequences`). -/
def firstFormLiftT (U : Config N (nn h m (k + 1) 0)) :
    Form1 N (nn h m (k + 1) 0) →ₗ[ℂ] Form1 N (nn h m k 0) :=
  transpose (pairForm1 (((2 * h + 1 : ℕ) : ℝ) : ℂ)) (pairForm1 1)
    (pairForm1_nondegenerate (by positivity)) (firstFormLift U)

end MultiscaleAverages

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies WilsonLoop

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

/-- **`Ũ = M(U^B)`** on the finest lattice of run A (Supplement `def:two-run-step`(ii)). -/
def averageMap (U : Config N (SequenceAverages.N0 sh.fine)) : Config N (SequenceAverages.N0 A) :=
  firstAverage (h := hS A) (m := A.mT) (k := A.k) (fun _ ↦ True) lg U

/-- **`Q₁`** for the two sequences (Supplement `def:two-local-sequences`(iv)). -/
def fieldMap (U : Config N (SequenceAverages.N0 sh.fine)) :
    Form1 N (SequenceAverages.N0 sh.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A) :=
  firstQ (h := hS A) (m := A.mT) (k := A.k) U

/-- **The map `Π` on sources in divergence form**, `(K, ψ, p) ↦ (Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)`
(Supplement `eq:divergence-source-map`). -/
def sourceMap (U : Config N (SequenceAverages.N0 sh.fine))
    (s : Form2 N (SequenceAverages.N0 sh.fine) × Form0 N (SequenceAverages.N0 sh.fine) ×
      Form1 N (SequenceAverages.N0 sh.fine)) :
    Form2 N (SequenceAverages.N0 A) × Form0 N (SequenceAverages.N0 A) ×
      Form1 N (SequenceAverages.N0 A) :=
  (firstQ2 (h := hS A) (m := A.mT) (k := A.k) U s.1,
    SequenceOperators.firstQp (h := hS A) (m := A.mT) (k := A.k) U s.2.1,
    firstFormLiftT (h := hS A) (m := A.mT) (k := A.k) U s.2.2)

/-- **`Π(0, 0, p') = (0, 0, 𝓛ᵀp')`** (Supplement `lem:two-run-parameter-operators`). -/
theorem sourceMap_one_form (U : Config N (SequenceAverages.N0 sh.fine))
    (p : Form1 N (SequenceAverages.N0 sh.fine)) :
    sh.sourceMap U (0, 0, p) =
      (0, 0, firstFormLiftT (h := hS A) (m := A.mT) (k := A.k) U p) := by
  refine Prod.ext (funext fun μ ↦ funext fun μ' ↦ ?_) (Prod.ext (map_zero
    (SequenceOperators.firstQp (h := hS A) (m := A.mT) (k := A.k) U)) rfl)
  have h : Q2step (hS A) A.mT (A.k + 1) 0 U 0 μ μ' = 0 := funext fun y ↦
    (Q2step_apply _ _ _ _ _).trans ((congrArg _ meanTransport_zero).trans (smul_zero _))
  exact (congrArg (Form0.castₗ (nn_succ_succ (hS A) A.mT A.k 0)) h).trans (map_zero _)

/-- **The quadruple `𝔮^A = (Ũ, Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)`** of run A (Supplement
`def:two-run-step`(ii)). -/
def quadMap (Φ : Quad sh.fine N) : Quad A N where
  U := sh.averageMap Φ.U
  K := (sh.sourceMap Φ.U (Φ.K, Φ.ψ, Φ.p)).1
  ψ := (sh.sourceMap Φ.U (Φ.K, Φ.ψ, Φ.p)).2.1
  p := (sh.sourceMap Φ.U (Φ.K, Φ.ψ, Φ.p)).2.2

theorem isLayerBond_succ (hE : sh.E = Set.univ) {q : ℕ × Tor (ellT A.L A.mT) × Fin 4}
    (hq : SequenceIndex.IsLayerBond A q) :
    SequenceIndex.IsLayerBond sh.fine (q.1 + 1, q.2) := by
  have hΩ (j : ℕ) : sh.fine.Ω (j + 1) = A.Ω j := by
    rcases j.eq_zero_or_pos with rfl | hj
    · rw [sh.fine_Ω_one, hE, A.Ω_zero]
    · exact sh.fine_Ω_succ hj
  have hstep : step sh.fine (q.1 + 1) q.2.2 = step A q.1 q.2.2 :=
    congrArg (fun r : ℝ ↦ fun ν ↦ if ν = q.2.2 then (r : AddCircle (ellT A.L A.mT)) else 0)
      (A.sp_shift q.1)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hq
  refine ⟨Nat.succ_le_succ h₁, (sh.fine_TL_succ _).symm ▸ h₂, ?_, ?_, ?_⟩
  · rwa [hΩ, hstep]
  · rwa [hΩ]
  · rwa [hΩ, hstep]

/-- **A bond of a layer of run A as a bond of the same layer of run B**, when `Ω^B_1 = 𝕋`
(Supplement `def:two-run-step`). -/
def layerBond (hE : sh.E = Set.univ) (c : LBond A) : LBond sh.fine :=
  ⟨(c.1.1 + 1, c.1.2), sh.isLayerBond_succ hE c.2⟩

/-- **The map `Π` on data**: the identity, read on the common layers (Supplement
`def:two-run-families`). -/
def rowMap (hE : sh.E = Set.univ) (ν : LBond sh.fine → Mat) : LBond A → Mat :=
  fun c ↦ ν (sh.layerBond hE c)

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-! ### Close families -/

section Close

variable {A : SeqDom} (sh : A.IsLocalShift) {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {hM' : 12 ≤ sh.fine.L ^ sh.fine.mM} {hR' : 12 * sh.fine.L ≤ sh.fine.R}
  {ΩA : Set (Tor (ellT A.L A.mT))} {ΩB : Set (Tor (ellT sh.fine.L sh.fine.mT))}
  {hD : GridDirichlet A hM hR ΩA} {hD' : GridDirichlet sh.fine hM' hR' ΩB} {RW RW' : ℕ}

/-- **The same cube in the two runs**: the scale of run B is one more, and the centres agree
(Supplement `sec:two-run-families`: the cubes of the walks of the two runs are the same). -/
def IsSameCube (q : Cube A hM hR) (q' : Cube sh.fine hM' hR') : Prop :=
  (q'.1 : ℕ) = q.1 + 1 ∧ cubeC hM' hR' (q := q') = cubeC hM hR (q := q)

/-- **The same walk in the two runs**: the same cubes with the same radii. -/
def IsSameWalk (ω : RWalk hD RW) (ω' : RWalk hD' RW') : Prop :=
  List.Forall₂ (fun c c' ↦ IsSameCube sh c.1 c'.1 ∧ c'.2 = c.2) ω.cubes ω'.cubes

variable {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℂ F₂] {IA IB : Type}

open Classical in
/-- **The bounds of the defects** `D_ι = Π K^B_ι - K^A_ι Π` of two families at one pair of
quadruples (Supplement `def:two-run-families`), for the walks of the set `Y`, with the numbers
`ε b'_ι`: the defect reads the last cube `□̃^{r+5}`, vanishes off the first, and has the bound (W1)
with the block norm of run A on the left and that of run B on the right. -/
structure HasDefectBounds (κ₁ : ObjKind (N := N) (S := sh.fine) F₁)
    (κ₂ : ObjKind (N := N) (S := A) E₂) (π₁ : F₁ → E₁) (π₂ : F₂ → E₂)
    (Y : Set (Tor (ellT A.L A.mT))) (ωA : IA → RWalk hD RW) (KA : IA → Quad A N → E₁ →L[ℂ] E₂)
    (ωB : IB → RWalk hD' RW') (KB : IB → Quad sh.fine N → F₁ →L[ℂ] F₂) (ΦA : Quad A N)
    (ΦB : Quad sh.fine N) (p : ℤ) (B ε δ : ℝ) (e : IA ≃ IB) (b : IA → ℝ) : Prop where
  /-- The two families have the same walks. -/
  walk : ∀ ι, IsSameWalk sh (ωA ι) (ωB (e ι))
  /-- The numbers `b'_ι` are nonnegative. -/
  nonneg : ∀ ι, 0 ≤ b ι
  /-- (W3) for the numbers `b'_ι`. -/
  majorant : ∀ (q : Cube A hM hR) (r : ℕ) (s : Finset IA), (∀ ι ∈ s, (ωA ι).first = (q, r)) →
    ∑ ι ∈ s, b ι ≤ B
  /-- The defect reads its argument on the last cube. -/
  reads_last : ∀ ι, (ωB (e ι)).X ⊆ sh.fine.ef ⁻¹' Y → ∀ f f',
    κ₁.rest (enl (ωB (e ι)).last.1 ((ωB (e ι)).last.2 + 5)) f =
      κ₁.rest (enl (ωB (e ι)).last.1 ((ωB (e ι)).last.2 + 5)) f' →
    π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f) = π₂ (KB (e ι) ΦB f') - KA ι ΦA (π₁ f')
  /-- The defect vanishes off the first cube. -/
  vanishes_first : ∀ ι, (ωB (e ι)).X ⊆ sh.fine.ef ⁻¹' Y → ∀ f (y : Bp A),
    y.1 ∉ enl (ωA ι).first.1 ((ωA ι).first.2 + 5) →
      κ₂.blk ΦA.U (π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f)) y = 0
  /-- The bound (W1) of the defect.  The point `z` is `y`, as a point of the finest lattice of
  run B. -/
  bound : ∀ ι, (ωB (e ι)).X ⊆ sh.fine.ef ⁻¹' Y → ∀ f (y : Bp A) (z : Bp sh.fine),
    sh.fine.ef z.1 = A.ef y.1 → y.1 ∈ enl (ωA ι).first.1 ((ωA ι).first.2 + 5) →
      κ₂.blk ΦA.U (π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f)) y ≤
        ε * b ι * vectorBlockSpacing A y.1 ^ p *
          ∑ y' : Bp sh.fine with y'.1 ∈ enl (ωB (e ι)).last.1 ((ωB (e ι)).last.2 + 5),
            Real.exp (-(δ * (ωB (e ι)).dist z.1 y'.1)) * κ₁.blk ΦB.U f y'

/-- **Two families of walk terms are `(ε, δ)`-close at a pair of quadruples** on `Y` (Supplement
`def:two-run-families`): for some matching of the index sets, and some numbers `b'_ι` with (W3) for
the constant `B`. -/
def AreCloseFamiliesAt (κ₁ : ObjKind (N := N) (S := sh.fine) F₁)
    (κ₂ : ObjKind (N := N) (S := A) E₂) (π₁ : F₁ → E₁) (π₂ : F₂ → E₂)
    (Y : Set (Tor (ellT A.L A.mT))) (ωA : IA → RWalk hD RW) (KA : IA → Quad A N → E₁ →L[ℂ] E₂)
    (ωB : IB → RWalk hD' RW') (KB : IB → Quad sh.fine N → F₁ →L[ℂ] F₂) (ΦA : Quad A N)
    (ΦB : Quad sh.fine N) (p : ℤ) (B ε δ : ℝ) : Prop :=
  ∃ e b, HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ωA KA ωB KB ΦA ΦB p B ε δ e b

end Close

/-! ### The numbers -/

/-- **The numbers of a step of two runs**, on which the constants of the comparison depend besides
the gauge group (Supplement `def:two-run-step`, `prop:two-run-families-second`).  The block size `M`
is not among them. -/
structure TwoRunNumbers where
  /-- The scale factor. -/
  L : ℕ
  /-- The block size of the walks is `M_w = L^{m_w}`. -/
  mw : ℕ
  /-- The walk radius. -/
  RW : ℕ
  /-- The radius of the local domains. -/
  RX : ℕ
  /-- The exponent `β` of the block norms of run A. -/
  β : ℝ
  /-- `0 < β`. -/
  β_pos : 0 < β
  /-- `β < 1`. -/
  β_lt_one : β < 1
  /-- The parameter `κ₁`. -/
  κ : ℝ
  /-- `0 ≤ κ₁`. -/
  κ_nonneg : 0 ≤ κ
  /-- The common constant of the families. -/
  B : ℝ
  /-- The common rate of the families. -/
  δ : ℝ
  /-- The rate of the field estimates, and of the weights in (T1)-(T3). -/
  θ : ℝ
  /-- `0 < θ`. -/
  θ_pos : 0 < θ
  /-- The smallness constant of the cube domains. -/
  ccube : ℝ
  /-- The smallness constant of the local domains. -/
  cE : ℝ
  /-- The bound of the second entries in the local domains. -/
  γ : ℝ
  /-- The radius of the ball of the linearising map. -/
  a₃ : ℝ
  /-- The radius of the ball of the fixed point. -/
  a₅ : ℝ
  /-- The constraint radius `c₁₂`. -/
  c₁₂ : ℝ
  /-- `0 < c₁₂`. -/
  c₁₂_pos : 0 < c₁₂
  /-- The field bound `C₁₉`. -/
  C₁₉ : ℝ
  /-- The constant `B_s` of (T1)-(T3). -/
  Bs : ℝ
  /-- The constant `C'_fam` of the closeness of the families. -/
  Cfam : ℝ
  /-- The rate `δ'_fam` of the closeness of the families. -/
  δfam : ℝ
  /-- `0 < δ'_fam`. -/
  δfam_pos : 0 < δfam

namespace TwoRunNumbers

variable (ν : TwoRunNumbers)

/-- **`β₀ = ½(1 + β)`**, the exponent of run B (Supplement `def:two-run-families`). -/
def β₀ : ℝ := (1 + ν.β) / 2

/-- **The exponent `γ_u`**, after its decrease before Supplement `lem:two-run-vertex`. -/
def γu : ℝ := ν.β₀ * (ν.β₀ - ν.β) / (2 * (1 + ν.β₀)) * (ν.β₀ - ν.β) / (4 + ν.β₀)

theorem β_lt_β₀ : ν.β < ν.β₀ := by have := ν.β_lt_one; unfold β₀; linarith

theorem γu_pos : 0 < ν.γu := by
  have h := sub_pos.2 ν.β_lt_β₀
  have h₀ := ν.β_pos.trans ν.β_lt_β₀
  unfold γu
  positivity

/-- The families `E` have the numbers `ν`, at the exponent `b`. -/
structure IsNumbersOf {G : GaugeGroup N} {hG : G.LieInput} [NeZero N] {T : SeqDom} {m n : ℕ}
    (E : ParameterFamilies T hG m n ν.κ) (b : ℝ) : Prop where
  L_eq : T.L = ν.L
  mM_eq : T.mM = ν.mw
  RW_eq : E.RW = ν.RW
  RX_eq : E.RX = ν.RX
  β_eq : E.β = b
  B_eq : E.B = ν.B
  δ_eq : E.δ = ν.δ
  ccube_eq : E.ccube = ν.ccube
  cE_eq : E.cE = ν.cE
  γ_eq : E.γ = ν.γ
  θ_eq : E.θ = ν.θ
  a₃_eq : E.a₃ = ν.a₃
  a₅_eq : E.a₅ = ν.a₅
  c₁₂_eq : E.c₁₂ = ν.c₁₂
  C₁₉_eq : E.C₁₉ = ν.C₁₉

end TwoRunNumbers

/-! ### The step -/

variable [NeZero N] {G : GaugeGroup N}

/-- **The conditions (T1)-(T3)** of Core `def:operator-triple` for the operators with parameters of
the families `E` at the quadruple `Φ`, at the exponent `b`, the constant `B` and the rate `θ`. -/
structure ParameterFamilies.IsTripleAt {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
    (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N) (b B θ : ℝ) :
    Prop where
  /-- (T1) and (T3). -/
  bounds : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
    (E.operators Yc σ s Φ) b B θ
  /-- (T2). -/
  hessian : RetainedTripleSetHessian hG (ZSigma E.hD m n Yc σ) Φ.U (E.operators Yc σ s Φ) b B θ

/-- **The terms of `G̃` act on the current of their source** (Core `prop:parameter-field`(ii), the
hypothesis of upstream's `pf_fixedPoints_at`): `K_ι(Φ) 𝔰 = K'_ι(Φ) f_𝔰`, and `K'_ι` reads the bonds
of the last cube only.  So `G̃(s) f_𝔰` is the operator with parameters of the family at `𝔰`. -/
def ParameterFamilies.ActsOnCurrents {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
    (E : ParameterFamilies T hG m n κ) : Prop :=
  ∃ K' : E.IT → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T),
    (∀ i Φ, E.KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
    ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 T))),
      (∀ μ x, x ∈ enl (E.ωT i).last.1 0 → x ∈ SequenceOperators.bondsOf Ω μ) →
        (K' i Φ).comp (LinearMap.toContinuousLinearMap (SequenceOperators.piF1 hG Ω)) = K' i Φ

/-- **The centres and the parameters in a set `Y`** (Core `def:parameter-operators`; Supplement
`def:two-run-step`(i)): `σ` is a set of cubes outside the centre `Y_c`, the parameters are bounded
by `e^κ`, and `Y(σ) ⊆ Y`.  As in `ParameterFamilies.IsDefinedAt` the bound is strict.  The
parameters are complex; the statements which the source has for real parameters ask it. -/
structure IsParameterIn (T : SeqDom) (m n : ℕ) (κ : ℝ) (Y Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) : Prop where
  /-- The cubes of `σ` carry a parameter. -/
  cells : (σ : Set (Tor (ellT T.L T.mT))) ⊆ paramCubes (S := T) m n Yc
  /-- `|s(Δ)| < e^κ`. -/
  norm_lt : ∀ c ∈ σ, ‖s c‖ < Real.exp κ
  /-- `Y(σ) ⊆ Y`. -/
  region_subset : ParameterFamilies.region T m n Yc σ ⊆ Y

/-- **A step of two runs** (Supplement `def:two-run-step`) from `a_n` to `a_{n+1}` in the torus
setting, at corresponding quadruples on a set `Y`, for the numbers `ν` (see the implementation
notes for `Y` and for the operators). -/
structure TwoRunStep (hG : G.LieInput) (ν : TwoRunNumbers) where
  /-- The old sequence of run A, with the block size of the walks. -/
  A : SeqDom
  /-- The old sequence of run B is `shift.fine`. -/
  shift : A.IsLocalShift
  /-- The cubes of the parameters have the side `M a_n`, `M = L^m`. -/
  m : ℕ
  /-- The scale of the step. -/
  n : ℕ
  /-- `n ≥ 1`. -/
  one_le_n : 1 ≤ n
  /-- `n ≤ k`. -/
  n_le : n ≤ A.k
  /-- The torus setting of run A. -/
  Ω_eq : ∀ j ≤ n, A.Ω j = Set.univ
  /-- The layers end at `Γ_n`. -/
  Ω_succ_eq : A.Ω (n + 1) = ∅
  /-- The torus setting of run B at its additional scale. -/
  E_eq : shift.E = Set.univ
  /-- The walk families of run A. -/
  famA : ParameterFamilies A hG m n ν.κ
  /-- The walk families of run B. -/
  famB : ParameterFamilies shift.fine hG m (n + 1) ν.κ
  /-- The numbers of the families of run A, at the exponent `β`. -/
  numA : ν.IsNumbersOf famA ν.β
  /-- The numbers of the families of run B, at the exponent `β₀`. -/
  numB : ν.IsNumbersOf famB ν.β₀
  /-- The terms of `G̃` of run A act on currents. -/
  actsA : famA.ActsOnCurrents
  /-- The terms of `G̃` of run B act on currents. -/
  actsB : famB.ActsOnCurrents
  /-- The Dirichlet domains are the same. -/
  ΩD_eq : famB.ΩD = famA.ΩD
  /-- The condition of Core `lem:parameter-walks` on `M`, for the rate `δ'_fam`. -/
  rate_le : 2 ^ 14 * ν.κ ≤ ν.δfam * (A.L : ℝ) ^ m
  /-- The set of the quadruples. -/
  Y : Set (Tor (ellT A.L A.mT))
  /-- The quadruple `𝔮^B = (U^B, K, ψ, p)`. -/
  quadB : Quad shift.fine N
  /-- `U^B` is a gauge field. -/
  gauge : LatticeKappa.IsGField G quadB.U
  /-- `K` has values in `𝔤`. -/
  K_mem : ∀ μ μ' x, quadB.K μ μ' x ∈ G.lie
  /-- `K` is antisymmetric. -/
  K_skew : ∀ μ μ' x, quadB.K μ μ' x = -quadB.K μ' μ x
  /-- `ψ` has values in `𝔤`. -/
  ψ_mem : ∀ x, quadB.ψ x ∈ G.lie
  /-- `p` has values in `𝔤`. -/
  p_mem : ∀ μ x, quadB.p μ x ∈ G.lie
  /-- `p` is extended by zero beyond the distance `3a₀` of `Y`. -/
  p_eq_zero : ∀ μ x, (∀ y ∈ Y, 3 * a0 A < dist (shift.fine.ef x) y) → quadB.p μ x = 0
  /-- `𝔮^A` is admissible on `Y`. -/
  admA : WalkFamilies.Admissible famA.hD famA.RW
    (QXT (hM := famA.hM) (hR := famA.hR) G famA.ccube famA.cE famA.RX famA.γ famA.β)
    (A.ef ⁻¹' Y) (shift.quadMap quadB)
  /-- `𝔮^B` is admissible on `Y`. -/
  admB : WalkFamilies.Admissible famB.hD famB.RW
    (QXT (hM := famB.hM) (hR := famB.hR) G famB.ccube famB.cE famB.RX famB.γ famB.β)
    (shift.fine.ef ⁻¹' Y) quadB
  /-- The families of `H` are close (`prop:two-run-families-second`). -/
  closeH : AreCloseFamiliesAt shift (dataKind shift.fine) (fieldKind1 ν.β) (shift.rowMap E_eq)
    (shift.fieldMap quadB.U) Y famA.ωH famA.KH famB.ωH famB.KH (shift.quadMap quadB) quadB (-1) ν.B
    (ν.Cfam * (a0 A / sp A.L A.k n) ^ ν.γu) ν.δfam
  /-- The families of `H₀` are close. -/
  closeH₀ : AreCloseFamiliesAt shift (dataKind shift.fine) (fieldKind1 ν.β) (shift.rowMap E_eq)
    (shift.fieldMap quadB.U) Y famA.ω₀ famA.K₀ famB.ω₀ famB.K₀ (shift.quadMap quadB) quadB (-1) ν.B
    (ν.Cfam * (a0 A / sp A.L A.k n) ^ ν.γu) ν.δfam
  /-- The families of `G̃` are close on sources in divergence form. -/
  closeG : AreCloseFamiliesAt shift (divKind ν.β₀) (fieldKind1 ν.β) (shift.sourceMap quadB.U)
    (shift.fieldMap quadB.U) Y famA.ωT famA.KT famB.ωT famB.KT (shift.quadMap quadB) quadB 1 ν.B
    (ν.Cfam * (a0 A / sp A.L A.k n) ^ ν.γu) ν.δfam
  /-- (T1)-(T3) for run A at both exponents. -/
  tripleA : ∀ Yc σ s, IsParameterIn A m n ν.κ Y Yc σ s → ∀ b, b = ν.β ∨ b = ν.β₀ →
    famA.IsTripleAt Yc σ s (shift.quadMap quadB) b ν.Bs ν.θ
  /-- (T1)-(T3) for run B at both exponents. -/
  tripleB : ∀ Yc σ s, IsParameterIn A m n ν.κ Y Yc σ s → ∀ b, b = ν.β ∨ b = ν.β₀ →
    famB.IsTripleAt Yc σ s quadB b ν.Bs ν.θ
  /-- The bound `γ` of `𝔰 = (K, ψ, p)`. -/
  γ : ℝ
  /-- `‖𝔰‖_{β₀,1} ≤ γ` on `Y`. -/
  source_le : retainedTripleSetSourceNorm (S := shift.fine) Y quadB.U (fun _ ↦ 1) ν.β₀
    (quadB.K, quadB.ψ, quadB.p) ≤ γ
  /-- The bound of `p` holds at all bonds. -/
  p_le : ∀ μ x, sp A.L A.k n ^ 3 * ‖quadB.p μ x‖ ≤ γ
  /-- The bound `α` of the curvature. -/
  α : ℝ
  /-- `0 ≤ α`. -/
  α_nonneg : 0 ≤ α
  /-- `α ≤ 1`. -/
  α_le_one : α ≤ 1
  /-- `|U^B(∂p) - 1| ≤ α (a_{-1}/a_n)²` in `Y`. -/
  curvature : BlockHolonomies.PlaqBoundHS quadB.U (shift.fine.ef ⁻¹' Y)
    (α * (a0 shift.fine / sp A.L A.k n) ^ 2)

namespace TwoRunStep

variable {hG : G.LieInput} {ν : TwoRunNumbers} (T : TwoRunStep hG ν)

/-- The spacing `a_n` of the step. -/
def spacing : ℝ := sp T.A.L T.A.k T.n

/-- **`ε_n = (a₀/a_n)^{γ_u}`** (Supplement `def:two-run-step`). -/
def ε : ℝ := (a0 T.A / T.spacing) ^ ν.γu

/-- The quadruple `𝔮^A` of run A. -/
def quadA : Quad T.A N := T.shift.quadMap T.quadB

theorem spacing_pos : 0 < T.spacing := Lattices.sp_pos T.A.Lpos _

theorem ε_pos : 0 < T.ε :=
  Real.rpow_pos_of_pos (div_pos (a0_pos T.A) T.spacing_pos) _

/-- The number `γ` is nonnegative. -/
theorem γ_nonneg : 0 ≤ T.γ :=
  (mul_nonneg (pow_nonneg T.spacing_pos.le 3) (norm_nonneg _)).trans (T.p_le 0 0)

/-- **The centres and the parameters of the step** (Supplement `def:two-run-step`(i)). -/
def IsParameter (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
    (s : Tor (ellT T.A.L T.A.mT) → ℂ) : Prop := IsParameterIn T.A T.m T.n ν.κ T.Y Yc σ s

/-- **At the corresponding quadruples the averages to `T^{(n)}` agree**, `M^{n+1}(U^B) = M^n(Ũ)`
(Supplement `prop:two-run-remainder`(i)). -/
theorem average_eq (j : ℕ) :
    (Mpow (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True) lg T.quadB.U (j + 1)).cast
        (nn_succ_succ (hS T.A) T.A.mT T.A.k j) =
      Mpow (hS T.A) T.A.mT T.A.k (fun _ ↦ True) lg T.quadA.U j :=
  Mpow_succ_cast _ _ T.quadB.U j

end TwoRunStep

end WilsonLoop
end CoreLean
