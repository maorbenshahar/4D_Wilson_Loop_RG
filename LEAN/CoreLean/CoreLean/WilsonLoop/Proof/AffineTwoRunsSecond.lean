module

public import CoreLean.WilsonLoop.Core.CellIdentitySecond
public import CoreLean.WilsonLoop.Proof.AffineTwoRuns
public import CoreLean.WilsonLoop.Proof.SmallRegularSecond
import CoreLean.WilsonLoop.Proof.RegularTermAgreement

/-!
# Infinite-volume cell cancellation for the second family

Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:cell-identity`(iii), "of either kind": the identity for
the families of Core `def:derived-terms`, which are regular along classes of pairs with their gauge
fields. For the regular terms see `cellIdentity_infiniteVolume`. The difference of the coefficients
of two runs, Supplement `lem:affine-two-runs`, follows from the identities of both runs by
`abs_beta_sub_le`, which does not depend on the kind.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {C : CubeSystem}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "T" m => C.onTorus (C.mT + m) (Nat.le_add_right _ _)

/-- **Supplement `lem:cell-identity`(iii) for the second family**, with the action evaluated by
(ii): the statement of `cellIdentity_infiniteVolume` for families `E m` which are regular along
classes `𝔒 m` of pairs with their gauge fields (Core `def:derived-terms`).

The classes contain the pairs of a size `ρ` over the gauge field `1`, with one `ρ` for all covers.
The affine Hessian reads the terms at these pairs, and regularity along `𝔒 m` says nothing about
the values off `𝔒 m`. For the sets `𝔓_j(X)`, the classes `(Φ m).Sp.derivedOver` of a step, the
membership is Supplement `lem:free-field-pairs` over the trivial pair.

The proof is that of the first kind (`cellIdentity_infiniteVolume_of_isSmallRegular`). The energy of
an affine field in a cell tends to zero by Core `lem:cell-energy`, which applies since a family of
the second kind with a reference coefficient is regular at the small fields
(`StepFrame.exists_isSmallRegular_of_isCoefficient`), and the tail is that of
`lem:cell-identity`(i).

Assumed here, as there: the agreement `hag` of the families on small domains (Core
`eq:small-domain-agreement`, expected from [WL] `lem:infinite-volume`(ii)) and the coefficient `hc`
of each family with the reference length `href`, half the period (expected from [WL]
`eq:beta-definition`). -/
theorem cellIdentity_infiniteVolume_of_isRegularAlong (hsimple : G.IsSimple) (hL : 49 ≤ C.L)
    {j : ℕ} (hj : j + 1 ≤ C.k)
    (Φ : ∀ m : ℕ, StepFrame (T m) G)
    (E : ∀ m : ℕ, ∀ i : ℕ, ∀ hi : i ≤ C.k, RegularFamily N ((T m).pi i hi) ((T m).cells i hi))
    {P₀ : DerivedConstants G.lieInput_of_compactSpace C.L} (hP₀ : P₀.Good)
    {βd Br : ℝ} {mc : ℕ} (hd : βd ≤ P₀.βb) (hP : ∀ m, (Φ m).Pd.HasNumbers P₀ βd Br mc)
    (hmin : ∀ m, (Φ m).c.minimiser.IsMinimalOrbit (Φ m).c.hr (Φ m).c.hG)
    {α₀ α₁ E₀ κ β : ℝ} (ha : 0 < α₀) (ha' : 0 < α₁) (hκ : polarisationKappa ≤ κ)
    (hn : ∀ m, (Φ m).c.ᾱ₀ = α₀ ∧ (Φ m).c.ᾱ₁ = α₁ ∧ (Φ m).c.κ = κ ∧
      (Φ m).ref = (Φ 0).ref) (hδ : (C.M : ℝ)⁻¹ ≤ (Φ 0).ref.δ₆)
    {𝔒 : ∀ m : ℕ, PairSetsOver N ((T m).pi (j + 1) hj)}
    (hr : ∀ m, (E m (j + 1) hj).IsRegularAlong G (𝔒 m) E₀ κ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hmem : ∀ m, ∀ X ∈ Cubes.domains ((T m).pi (j + 1) hj).num,
      ∀ {v : Form1 N (T m).size × Form1 N (T m).size},
      IsNearSize G (T m).toScales (((T m).pi (j + 1) hj).unionSites X) (j + 1) βd ρ v →
      (nearPair (C.spacing 0 : ℂ) (((T m).pi (j + 1) hj).unionSites X) v.1 v.2, 1) ∈ 𝔒 m X)
    (hcov : ∀ m, (Φ m).c.IsCovariantFamily hj (E m (j + 1) hj))
    (hag : ∀ m, Cover.AgreeOnSmallDomains (S := (Φ m).D₀.toSeqDom)
      (S' := (Φ (m + 1)).D₀.toSeqDom) (d := 1) ⟨rfl, rfl, rfl, rfl⟩
      (Φ m).Q₀ (Φ (m + 1)).Q₀ (j + 1) α₀ α₁
      (regularTermFamily (Φ m).D₀ (E m) (j + 1))
      (regularTermFamily (Φ (m + 1)).D₀ (E (m + 1)) (j + 1)))
    (href : ∀ m, (Φ m).ℓr = ellT C.L (C.mT + m) / 2)
    (hc : ∀ m, (Φ m).IsCoefficient (E m) E₀ β (j + 1) hj)
    (b o : Fin 4 → ℤ) (ho : ∀ m, (fun μ ↦ ↑(o μ)) ∈ ((T m).pi (j + 1) hj).sites
      (fun μ ↦ b μ)) (F F' : Fin 4 → Fin 4 → Mat)
    (hF : ∀ μ ν, F μ ν ∈ G.lieC) (hF' : ∀ μ ν, F' μ ν ∈ G.lieC)
    (hs : ∀ μ ν, F ν μ = -F μ ν) (hs' : ∀ μ ν, F' ν μ = -F' μ ν) :
    ∃ H : Finset (Fin 4 → ℤ) → ℂ,
      (∀ X, ∀ᶠ m in atTop, (E m (j + 1) hj).affineCellTerm (Φ m).c.hG
        (C.spacing 0) b o F F' X = H X) ∧
      HasSum H ((β : ℂ) * ((C.M : ℂ) ^ 4 * (C.spacing (j + 1) : ℂ) ^ 4 *
        ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then ntr (F μ ν * F' μ ν) else 0)) := by
  -- [WL] `lem:infinite-volume`(ii): gives `hag` for the first family only;
  -- for the second the comparison is on the open classes.
  have _ := @StepFrame.FamiliesAgree.agreeOnSmallDomains
  have _ := @StepFrame.FamiliesAgree.regularC_eq_of_smallIn
  have hL' : 28 ≤ C.L := (by norm_num : 28 ≤ 49).trans hL
  -- the pairs near the trivial one lie in the classes over the gauge field `1`
  have hD : ∀ m, ∀ X ∈ Cubes.domains ((T m).pi (j + 1) hj).num,
      ∀ᶠ v in 𝓝 (0 : NearForms (T m).size (Φ m).c.hG),
        (nearChart (Φ m).c.hG (C.spacing 0 : ℂ) (((T m).pi (j + 1) hj).unionSites X) v, 1) ∈
          𝔒 m X := fun m X hX ↦
    RegularFamily.IsRegular.eventually_nearChart_mem (S := (T m).toScales)
      (π := (T m).pi (j + 1) hj) (D := fun X ↦ {q | (q, 1) ∈ 𝔒 m X}) hρ (hmem m X hX)
  obtain ⟨a, c, ha₀, hc₀, H⟩ := StepFrame.exists_isSmallRegular_of_isCoefficient
    G.lieInput_of_compactSpace C.seqDom P₀ hP₀
  refine cellIdentity_infiniteVolume_of_isSmallRegular hsimple hL hj Φ E hP₀ hd hP hmin ha ha' hκ hn
    hδ (mul_pos hc₀ (lt_min (lt_min ha ha') ha₀)) (fun m ↦ ?_)
    (fun m ↦ (hr m).isNearRegular hsimple (hD m))
    (𝔇 := fun m X ↦ {q | (q, 1) ∈ 𝔒 m X}) (fun m X hX z hz ↦ (hr m).holomorphicAlong X hX z hz 1)
    (fun m X hX z hz q hq ↦ (hr m).norm_le X hX z hz q ⟨1, hq⟩) hρ hmem hcov href hc hag b o ho
    F F' hF hF' hs hs'
  obtain ⟨h₀, h₁, h₂, -⟩ := hn m
  have h := H (Φ m) rfl (hP m).sameNumbers hL' (h₀ ▸ ha) (h₁ ▸ ha') (hc m) (hr m) (hD m)
  rwa [h₀, h₁, h₂] at h

end CoreLean.WilsonLoop

end
