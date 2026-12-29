module

public import CoreLean.WilsonLoop.Core.OldTermsLink
public import CoreLean.WilsonLoop.Core.SelfRepresentative
public import CoreLean.WilsonLoop.Core.StepClass

/-!
# The moves of the real roots in the classes of the densities of a run

Core `lem:minimiser-moves`(ii)–(iv) and `lem:space-pairs`: the configuration `e^{ia₀𝐀}U` with its
current, over a gauge field `U` with values in `G` which is a root of the constructions, is a pair
of the set `𝔓_m(X)` on an interior domain `X`, if `U` is regular on a margin of `X` and the field
`𝐀` is small.  For `𝐀 = 0` this is the pair `(U, J(U))`.  The minimiser roots of
`def:evaluation-pairs`(i) have this form, so that the terms of the second family are defined at them
(`prop:lower-scale-chain`).

## Main statements

* `exists_move_selfRoot_mem_orbitOver`: the statement for the sets on the torus.
* `StepFrame.HasClass.ofCurrent_mem_derived`: the pairs `(V, J(V))` on the lattice of the density.
* `exists_ofCurrent_move_mem_derived`: the statement for the classes of a frame.

## References

Core `lem:minimiser-moves`, `lem:space-pairs`, `lem:regular-membership`, `def:derived-terms`,
`prop:lower-scale-chain`.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational
  PairConcrete LatticePaths SpaceStability MovedPlaquette RetainedSmallField SequenceIndex
  WalkFamilies

variable {N : ℕ} [NeZero N]

/-- **The moves of a real root lie in the sets of the second family** (Core
`lem:minimiser-moves`(ii)–(iv), with `lem:space-pairs` and `lem:regular-membership`): there are
`c₅`, `c_dl`, `C_rm`, `c > 0`, which depend on `G`, `L` and the constants of the derived
configurations only, such that for a root `(U, J(U))` of the real roots, on an interior domain `X`
of the scale `m`, the pair of `e^{ia₀𝐀}U` with its current at the interior bonds lies in the
transforms of `𝔓_m(X)`, with the gauge field `U`.  The gauge field is regular on a margin of `X`
with the constant `t`, it has the gauges (E2), and `𝐀` has the bound
`min{r̄₂, c min{α₀, α₁}}`. -/
theorem exists_move_selfRoot_mem_orbitOver (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ}
    (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm c : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 1 ≤ S.mM → m₁ ≤ S.mM →
      S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {ρ : StepRadii} {r₀ r₁ cD : ℝ}, (ρ.const r₀ r₁ cD).IsValid N S.L →
    ∀ {𝓡 𝓡₀ : Set (Root S N)} {k' : ℕ} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))}
      {X' : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)},
      selfRoot hG S k' Ω' X' U ∈ 𝓡₀ → (∀ μ x, U μ x ∈ G.carrier) →
    ∀ {m : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}, m ≤ S.k →
      4 * (S.L ^ m + 2) < SequenceAverages.N0 S →
      IsBelow (selfRoot hG S k' Ω' X' U).P m Ω X →
      ((selfRoot hG S k' Ω' X' U).P.restrict m Ω X).IsInterior →
      ((selfRoot hG S k' Ω' X' U).P.restrict m Ω X).IsSeparated →
      LayerGauges S G Q.Br Ω m X (fun _ ↦ ρ.θ * r₀) U →
    ∀ {t α₀ α₁ : ℝ}, 0 < t → HasMargin hG S m X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k m) t U →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + t) ≤ cdl →
      Real.sqrt N * t ≤ 1 / 512 → t ≤ 1 / 512 → Crm * (t + t) ≤ α₀ / 2 → t ≤ α₀ / 2 →
      t ≤ α₁ / 2 → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
      α₀ ≤ r₀ / (4 * ρ.CJ) → α₁ ≤ r₁ / 4 →
    ∀ {A : Form1 N (SequenceAverages.N0 S)},
      IsMoveField Q m X U (min (cD * r₀) (c * min α₀ α₁)) A 0 →
    ∀ q : RetainedSmallField.PairOn (N := N) S X,
      q.1 = restrictSupport S (fineSet S X) (expMul (aC S) A U) →
      (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 →
        q.2 b = current (aC S) hG (expMul (aC S) A U) b.val.1 b.val.2) →
      (∀ b, q.2 b ∈ G.lieC) →
      (q, restrictSupport S (fineSet S X) U) ∈ orbitOver Q ρ r₀ r₁ cD 𝓡 𝓡₀ m α₀ α₁ X := by
  have hc := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨c₅, cdl, Crm, c₁, hc₅, hcdl, hCrm, hc₁, H₁⟩ :=
    exists_currentPair_rep G hG hGc hconn hc R₀ hR₀ P₀ hP₀ hSize hBox
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, H₂⟩ := move_root_mem G hG hGc hconn R₀ P₀ hP₀
  refine ⟨c₅, cdl, Crm, min c₁ (min a₆ c₁₅), hc₅, hcdl, hCrm, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hmc hM hm₁ hRM ρ r₀ r₁ cD hρ 𝓡 𝓡₀ k' Ω' X' U hrt hU m Ω X hm hN hb hint
    hsep hE2 t α₀ α₁ ht hmar n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 A hA q hq₁ hq₂ hq
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hα₀ : 0 ≤ α₀ := by linarith only [ht, n6]
  have hα₁ : 0 ≤ α₁ := by linarith only [ht, n7]
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL
  have hrep := H₁ S Q hSL hSame hϱ hmc hm₁ hRM hm ht n1 n2 n3 n4 n5 n6 n7
    ((mul_le_mul_of_nonneg_left (half_le_self hα₀) (by positivity)).trans
      (n8.trans (min_le_left _ _)))
    ((mul_le_mul_of_nonneg_left (half_le_self hα₁) (by positivity)).trans
      (n9.trans (min_le_left _ _))) hU hmar
  obtain ⟨F, hF, -⟩ := exists_joined_of_real (Q := Q) (𝓡 := 𝓡) hc hρ hm hN hrt hb hint hsep hU rfl
    (fun μ x ↦ current_mem_lie hG (SequenceAverages.a0 S) hU μ x) hE2 hrep
    ((half_le_self hα₀).trans n10) ((half_le_self hα₁).trans n11)
  have h₁ := H₂ S Q hSL hSame hϱ hmc (hSL ▸ hR₀) hM hρ hF hm hN hα₀ hα₁
    ((le_mul_of_one_le_left hα₀ hL₂).trans
      (n8.trans ((min_le_right _ _).trans (min_le_left _ _))))
    ((le_mul_of_one_le_left hα₁ hL).trans
      (n9.trans ((min_le_right _ _).trans (min_le_left _ _)))) hrep (A := A) (ψ' := 0) (by
      have h := min_le_min_left (cD * r₀) (mul_le_mul_of_nonneg_right
        ((min_le_right c₁ _).trans (min_le_right a₆ c₁₅)) (le_min hα₀ hα₁))
      exact ⟨hA.form_mem, hA.fun_mem, ⟨hA.form.sup.trans h, hA.form.grad.trans h,
        hA.form.holder.trans h⟩, hA.fun_sup.trans h, hA.fun_holder.trans h⟩)
  obtain ⟨e₁, e₂⟩ := movedPair_eq_move hG ((selfRoot hG S k' Ω' X' U).P.restrict m Ω X)
    (q := restrictPair S X U (current (aC S) hG U)) rfl (fun _ _ ↦ rfl) m Ω A 0
  have e₃ : MovedPlaquette.move U A (SequenceAverages.a0 S) = expMul (aC S) A U :=
    DirectAction.move_eq_expMul U A _
  refine orbitOver_congr_interior (derivedOver_subset_orbitOver h₁)
    (hq₁.trans ((congrArg (restrictSupport S (fineSet S X)) e₃).symm.trans e₁.symm))
    (fun b hb' ↦ (hq₂ b hb').trans ?_) hq
  refine Eq.trans ?_ (e₂ b hb').symm
  exact (congrFun (congrFun (movedSecond_current hG U A) _) _).symm

/-- A configuration on the lattice of the density with its current is a pair of the second family
of a frame, if it is a pair of the construction on the torus over a gauge field.  Core
`def:derived-terms`. -/
theorem StepFrame.HasClass.ofCurrent_mem_derived {G : GaugeGroup N} [CompactSpace G.carrier]
    {hG : G.LieInput} {C : CubeSystem} {Φ : StepFrame C G} (hΦ : Φ.HasClass) {j : ℕ}
    (hj : j ≤ C.k) (F : Finset (C.pi j hj).Idx)
    {X : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
    (hX : X = C.toTorus ((C.pi j hj).unionSites F)) {U V : Config N C.size}
    (h : (currentPair Φ.D₀.toSeqDom hG X (V.cast Φ.D₀.size_eq_N0),
      restrictSupport Φ.D₀.toSeqDom (fineSet Φ.D₀.toSeqDom X) (U.cast Φ.D₀.size_eq_N0)) ∈
        orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots j Φ.c.ᾱ₀ Φ.c.ᾱ₁ X) :
    PairOn.ofCurrent (aC Φ.D₀.toSeqDom) hG ((C.pi j hj).unionSites F) V ∈
      Φ.Sp.derived j hj F := by
  have hX₁ : fineSet Φ.D₀.toSeqDom X =
      Site.cast Φ.D₀.size_eq_N0 '' ((C.pi j hj).unionSites F : Set (Site C.size)) := by
    rw [hX]; exact Φ.D₀.ef_preimage_toTorus _
  refine ⟨U, ?_⟩
  rw [hΦ.derivedOver_eq j hj, ← pairOnEquiv_symm_currentPair (D := Φ.D₀) hG hX₁]
  exact (mem_torusOver_iff hX hX₁ fun b ↦ Config.cast_apply_cast Φ.D₀.size_eq_N0 U _ _).2 h

/-- **The moves of the real roots in the classes of a frame** (Core `lem:minimiser-moves`(ii)–(iv),
`def:derived-terms`, `prop:lower-scale-chain`): over a root of the frame `Φ` with the gauge field
`U`, the configuration `e^{ia₀𝐀}U` with its current is a pair of `Φ.Sp.derived` on every set of
cubes which is interior for the domains `Ω`, with the numbers of
`exists_move_selfRoot_mem_orbitOver`. -/
theorem exists_ofCurrent_move_mem_derived (G : GaugeGroup N) [CompactSpace G.carrier]
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ}
    (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm c : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < c ∧
    ∀ {C : CubeSystem} (Φ : StepFrame C G), Φ.HasClass → C.L = R₀.L →
      Φ.Q₀.P.SameNumbers P₀ → Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb →
      2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM → m₁ ≤ C.eM →
      C.L * (R₁ * C.L ^ m₁) ≤ C.L ^ C.eM →
      (C.L : ℝ) ^ 2 * Φ.c.ᾱ₀ ≤ c → (C.L : ℝ) * Φ.c.ᾱ₁ ≤ c →
    ∀ {k' : ℕ} {Ω' : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
      {X' : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} {U : Config N C.size},
      selfRoot hG Φ.D₀.toSeqDom k' Ω' X' (U.cast Φ.D₀.size_eq_N0) ∈ Φ.roots →
      (∀ μ x, U μ x ∈ G.carrier) →
    ∀ {j : ℕ} (hj : j ≤ C.k) (F : Finset (C.pi j hj).Idx)
      {Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
      {X : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))},
      X = C.toTorus ((C.pi j hj).unionSites F) →
      IsBelow (selfRoot hG Φ.D₀.toSeqDom k' Ω' X' (U.cast Φ.D₀.size_eq_N0)).P j Ω X →
      ((selfRoot hG Φ.D₀.toSeqDom k' Ω' X' (U.cast Φ.D₀.size_eq_N0)).P.restrict j Ω X).IsInterior →
      ((selfRoot hG Φ.D₀.toSeqDom k' Ω' X' (U.cast Φ.D₀.size_eq_N0)).P.restrict j Ω X).IsSeparated →
      LayerGauges Φ.D₀.toSeqDom G Φ.Q₀.Br Ω j X (fun _ ↦ Φ.ρ.θ * Φ.r₀)
        (U.cast Φ.D₀.size_eq_N0) →
    ∀ {t : ℝ}, 0 < t → HasMargin hG Φ.D₀.toSeqDom j X
        ((R₁ * Φ.D₀.toSeqDom.L ^ m₁ : ℕ) * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j) t
        (U.cast Φ.D₀.size_eq_N0) →
      20 * (C.L : ℝ) ^ 4 * (C.L : ℝ) ^ C.eM * t ≤ c₅ → (C.L : ℝ) ^ C.eM * (t + t) ≤ cdl →
      Real.sqrt N * t ≤ 1 / 512 → t ≤ 1 / 512 → Crm * (t + t) ≤ Φ.c.ᾱ₀ / 2 → t ≤ Φ.c.ᾱ₀ / 2 →
      t ≤ Φ.c.ᾱ₁ / 2 →
    ∀ {A : Form1 N C.size}, IsMoveField Φ.Q₀ j X (U.cast Φ.D₀.size_eq_N0)
        (min (Φ.cD * Φ.r₀) (c * min Φ.c.ᾱ₀ Φ.c.ᾱ₁)) (Form1.cast Φ.D₀.size_eq_N0 A) 0 →
      PairOn.ofCurrent (aC Φ.D₀.toSeqDom) hG ((C.pi j hj).unionSites F)
        (expMul (aC Φ.D₀.toSeqDom) A U) ∈ Φ.Sp.derived j hj F := by
  obtain ⟨c₅, cdl, Crm, c, hc₅, hcdl, hCrm, hc, H⟩ :=
    exists_move_selfRoot_mem_orbitOver G hG G.isClosed_mats hconn R₀ hR₀ P₀ hP₀ hSize hBox
  refine ⟨c₅, cdl, Crm, c, hc₅, hcdl, hCrm, hc, ?_⟩
  intro C Φ hΦ hL hSame hϱ hmc hm₁ hRM hα₀ hα₁ k' Ω' X' U hrt hU j hj F Ω X hX hb hint hsep hE2 t
    ht hmar n1 n2 n3 n4 n5 n6 n7 A hA
  have hn := hΦ.numbers j hj
  have hU' : ∀ μ x, U.cast Φ.D₀.size_eq_N0 μ x ∈ G.carrier := fun μ x ↦ by
    rw [← Site.cast_cast_symm Φ.D₀.size_eq_N0 x, Config.cast_apply_cast]
    exact hU _ _
  refine hΦ.ofCurrent_mem_derived hj F hX (U := U) ?_
  rw [expMul_cast]
  exact H Φ.D₀.toSeqDom Φ.Q₀ hL hSame hϱ hmc hn.one_le_mM hm₁ hRM hn.valid hrt
    hU' hn.scale hn.torus hb hint hsep hE2 ht hmar n1 n2 n3 n4 n5 n6 n7 hα₀ hα₁
    hn.α₀_le hn.α₁_le hA _ rfl (fun _ _ ↦ rfl) fun b ↦
      current_mem_lieC (aC Φ.D₀.toSeqDom) hG
        (expMul_mem (aC Φ.D₀.toSeqDom) hG (fun μ x ↦ hΦ.complex (hU' μ x)) hA.form_mem) _ _

end CoreLean.WilsonLoop

end
