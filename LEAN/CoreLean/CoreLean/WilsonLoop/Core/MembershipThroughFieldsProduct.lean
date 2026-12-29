module

public import CoreLean.WilsonLoop.Core.LinkProductBounds
public import CoreLean.WilsonLoop.Core.MembershipThrough
public import CoreLean.WilsonLoop.Core.MembershipThroughFieldsCollar
public import CoreLean.WilsonLoop.Core.MembershipThroughFieldsFactors

/-!
# The product since the last reset

## Main statements

* `Label.IsThirdPairOperation.localLinkStep` reads the gauge and the new field
  from the third pair outside the exceptional region.
* `LocalLinkStep.exists_product` transports all preceding factors into the
  current gauge. Only the final product must agree with the actual field locally.
* `ThroughFormation.Geometry.nonempty_productAt` constructs the local input
  for the sum estimate from the steps after a reset.

## References

Core `prop:membership-through`, `eq:through-product`, `eq:through-field`,
`eq:nested-links`, `prop:third-pair`(i), `lem:link-product`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {a b β : ℝ} {x : Site S.size}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- One link followed by a real gauge change, on precisely the bonds read in
`eq:link-product`. The first kind uses the identity gauge. -/
def LocalLinkStep (S : Scales) (G : GaugeGroup N) (b : ℝ) (x : Site S.size)
    (U V : Config N S.size) (A Y B : Form1 N S.size) : Prop :=
  ∃ u : Site S.size → GLN, (∀ z, u z ∈ G.carrier) ∧
    ∀ p, S.spacing 0 * d1 x p ≤ b → ∀ μ,
      U.gauge u μ p = V μ p ∧
      AdF1 u (movedForm (S.spacing 0) Y A) μ p = B μ p ∧
      ∀ j, AdF1 u (movedForm (S.spacing 0) Y A) μ (p + unit _ j) = B μ (p + unit _ j)

private theorem localLinkStep_one {U V : Config N S.size} {A Y B : Form1 N S.size}
    (H : ∀ p, S.spacing 0 * d1 x p ≤ b → ∀ μ, U μ p = V μ p ∧
      movedForm (S.spacing 0) Y A μ p = B μ p ∧ ∀ j,
      movedForm (S.spacing 0) Y A μ (p + unit _ j) = B μ (p + unit _ j)) :
    LocalLinkStep S G b x U V A Y B := by
  refine ⟨1, fun _ ↦ G.carrier.one_mem, ?_⟩
  have he (c : Form1 N S.size) : AdF1 1 c = c := by
    funext μ z
    simp [AdF1, Ad_one]
  rw [Config.gauge_one, he]
  exact H

/-- A restriction of the moved field, as at a level of the first kind. -/
theorem localLinkStep_restrict {U V : Config N S.size} {A Y B : Form1 N S.size}
    {X : Finset (Site S.size)} (hU : EqOnBondsIn X U V)
    (hB : EqOnBondsIn X (movedForm (S.spacing 0) Y A) B)
    (hx : ∀ p, S.spacing 0 * d1 x p ≤ b → ∀ z, dinf p z ≤ 2 → z ∈ X) :
    LocalLinkStep S G b x U V A Y B := by
  apply localLinkStep_one
  intro p hp μ
  have h (z : Site S.size) (hz : dinf p z ≤ 1) : (μ, z) ∈ bondsIn X :=
    mem_bondsIn.2 ⟨hx p hp z (by omega), hx p hp _ ((dinf_triangle p z _).trans
      ((Nat.add_le_add_left (dinf_self_add_unit z μ) _).trans (by omega)))⟩
  have hd := dinf_self p
  refine ⟨hU (μ,p) (h p (by omega)), hB (μ,p) (h p (by omega)), fun j ↦ ?_⟩
  exact hB (μ, p + unit _ j) (h (p + unit _ j)
    (dinf_self_add_unit p j))

/-- The actual far-field step of the second kind, including the final change
to the axial gauge. The incoming third frame is represented by its small logarithm. -/
theorem Label.IsThirdPairOperation.localLinkStep [NeZero N]
    {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {eMc : ℕ} {hG : G.LieInput} {β' t e eb α₀ : ℝ} {cr W₁ V : Config N C.size}
    {H₁ H₂ y₁ S₀ T₁ A H F J : Form1 N C.size} {v u : Site C.size → GLN}
    {w : Site C.size → G.carrier}
    {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {D : ThirdPairData N C.toScales} {x : Site C.size}
    (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
    (hu : ∀ z, u z ∈ G.carrier)
    (hW : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ D.hole) W₁
      (expMul (C.spacing 0 : ℂ) (movedForm (C.spacing 0) J F) D.base))
    (hA : ∀ c ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y \ D.hole),
      C.spacing 0 * ‖movedForm (C.spacing 0) J F c.1 c.2‖ < Real.log 2)
    (hx : ∀ p, C.spacing 0 * d1 x p ≤ b → ∀ z, dinf p z ≤ 2 →
      z ∈ (C.pi n ℓ.ord_le).unionSites Y \
        siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    LocalLinkStep C.toScales G b x D.base (D.gaugeField.gauge u) F J (AdF1 u D.form) := by
  have hD := h.isThirdPairData
  have hv := h.isSecondBoxes.gauge_mem
  obtain ⟨-, -, hU, hB⟩ := hD.eq_frame_of_far hG hv h.isThirdPairInput.third_eq hW hA
  refine ⟨u * D.boxGauge, fun z ↦ mul_mem (hu z) (hD.boxGauge_mem hv z), fun p hp μ ↦ ?_⟩
  have hd := dinf_self p
  have hbond (z : Site C.size) (hz : dinf p z ≤ 1) :
      (μ, z) ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y \
        siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n)) :=
    mem_bondsIn.2 ⟨hx p hp z (by omega), hx p hp _ ((dinf_triangle p z _).trans
      ((Nat.add_le_add_left (dinf_self_add_unit z μ) _).trans (by omega)))⟩
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · rw [← Config.gauge_gauge, Config.gauge]
    conv_rhs => rw [Config.gauge]
    rw [hU _ (hbond p (by omega))]
  · rw [AdF1, AdF1, hB _ (hbond p (by omega)), AdF1, Pi.mul_apply, Ad_mul]
  · rw [AdF1, AdF1, hB _ (hbond _ (dinf_self_add_unit p j)), AdF1, Pi.mul_apply, Ad_mul]

/-- **Core `eq:through-product` in logarithmic coordinates.** Transport every
earlier factor when the reference changes. The extensions of partial products
off the tested bonds may differ from the fields of the operations there. -/
theorem LocalLinkStep.exists_product {V : ℕ → Config N S.size} {F J : ℕ → Form1 N S.size}
    {n : ℕ} {κ : ℕ → ℝ} (hb : 0 ≤ b)
    (h₀ : IsLinkFactorAt S (V 0) (F 0) a b β x (κ 0))
    (hy : ∀ i < n, IsLinkFactorAt S (V i) (J i) a b β x (κ (i + 1)))
    (hs : ∀ i < n, LocalLinkStep S G b x (V i) (V (i + 1)) (F i) (J i) (F (i + 1))) :
    ∃ Z W : ℕ → Form1 N S.size, IsLinkFactorAt S (V n) (Z 0) a b β x (κ 0) ∧
      (∀ i < n, IsLinkFactorAt S (V n) (W i) a b β x (κ (i + 1))) ∧
      (∀ i < n, Z (i + 1) = movedForm (S.spacing 0) (W i) (Z i)) ∧
      ∀ p, S.spacing 0 * d1 x p ≤ b → ∀ μ,
        Z n μ p = F n μ p ∧ ∀ j, Z n μ (p + unit _ j) = F n μ (p + unit _ j) := by
  induction n with
  | zero => exact ⟨F, J, h₀, fun _ hi ↦ by omega, fun _ hi ↦ by omega,
      fun _ _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩
  | succ n ih =>
    obtain ⟨Z, W, hz, hw, hm, he⟩ := ih (fun i hi ↦ hy i (by omega)) (fun i hi ↦ hs i (by omega))
    obtain ⟨u, hu, h⟩ := hs n (by omega)
    have key {A : Form1 N S.size} {k : ℝ} (hA : IsLinkFactorAt S (V n) A a b β x k) :
        IsLinkFactorAt S (V (n + 1)) (AdF1 u A) a b β x k :=
      (hA.gauge hu).congr_config hb fun p hp μ ↦ (h p hp μ).1
    refine ⟨fun i ↦ AdF1 u (if i = n + 1 then movedForm (S.spacing 0) (J n) (Z n) else Z i),
      fun i ↦ AdF1 u (if i = n then J n else W i), by simpa using key hz, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · simpa only [ite_eq_right hi.ne] using key (hw i hi)
      · simpa using key (hy i (by omega))
    · intro i hi
      dsimp only
      rw [ite_eq_right (by omega : i ≠ n + 1)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · rw [ite_eq_right (by omega : i + 1 ≠ n + 1), ite_eq_right hi.ne, hm i hi, AdF1_movedForm]
      · rw [ite_eq_left rfl, ite_eq_left rfl, AdF1_movedForm]
    · intro p hp μ
      simp only [↓reduceIte]
      obtain ⟨-, h₁, h₂⟩ := h p hp μ
      obtain ⟨he₁, he₂⟩ := he p hp μ
      constructor
      · simpa only [AdF1, movedForm_apply, he₁] using h₁
      · intro j
        simpa only [AdF1, movedForm_apply, he₂ j] using h₂ j

namespace ThroughFormation.Geometry

variable {R : ℕ} {C : CubeSystem} {𝔟 : BoundaryParams C G} {T : ThroughFormation}
  {D : T.Geometry 𝔟 R} {s r : Fin (R + 1)} {x : Site C.size}

/-- **The two further sites of the fourth step of Core `prop:membership-through`.**
At a level of the first kind take `k = 0`, at one of the second kind take
`k = 8 M_c L^h`. Only the latter requires the exclusion defining the last reset.
Membership in the older domain is a separate issue at a common outer boundary. -/
theorem notMem_after_reset (hs : s < r) (hx : x ∈ (D.level r).Y)
    (hb : b ≤ D.units r x) {k : ℕ}
    (hk : (¬ T.second s.val ∧ k = 0) ∨
      (6 ≤ C.L ^ 𝔟.eMc ∧ k = 8 * C.L ^ 𝔟.eMc * C.L ^ (T.P s).oldOrder (T.n s) ∧
        x ∉ siteNbhd (D.level s).inside
          ((9 * C.L ^ 𝔟.eMc - 3) * C.L ^ (T.P s).oldOrder (T.n s))))
    (p) (hp : C.spacing 0 * d1 x p ≤ b) (z) (hz : dinf p z ≤ 2) :
    z ∉ siteNbhd (D.level s).inside k := by
  intro h
  have hp₁ := hp.trans (hb.trans (D.spacingAt_le_old hs hx))
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hd := (div_le_one (((D.level s).smallOld.chainOldSeq D.large).spacingAt_pos x)).2 hp₁
  rw [spacing_mul_div_spacingAt] at hd
  have hd' : d1 x p ≤ C.L ^ ((D.level s).smallOld.chainOldSeq D.large).toDomSeq.sc x := by
    exact_mod_cast (div_le_one (by positivity)).1 hd
  have hh := pow_pos C.L_pos ((T.P s).oldOrder (T.n s))
  have hm := pow_pos C.L_pos 𝔟.eMc
  have hmh := Nat.mul_le_mul_right (C.L ^ (T.P s).oldOrder (T.n s)) hm
  have hp₂ := mem_siteNbhd_of_dinf_le h (dinf_comm z p ▸ hz) (le_refl (k + 2))
  have ho := (D.level s).smallOld.sc_le_oldOrder D.large 𝔟.eMc_add_two_le hd'
    (siteNbhd_mono Subset.rfl (by
      rcases hk with ⟨-, rfl⟩ | ⟨h₆, rfl, -⟩
      · omega
      · have := Nat.mul_le_mul_right (C.L ^ (T.P s).oldOrder (T.n s)) h₆
        rw [mul_assoc]
        omega) hp₂)
  have hd₂ := (dinf_le_d1 x p).trans (hd'.trans (Nat.pow_le_pow_right C.L_pos ho))
  rcases hk with ⟨h₁, rfl⟩ | ⟨h₆, rfl, h₂⟩
  · apply h₁
    refine (D.kind s).2 ⟨x, mem_inter.2 ⟨D.Y_subset_X hs hx,
      mem_siteNbhd_of_dinf_le hp₂ (dinf_comm p x ▸ hd₂) ?_⟩⟩
    rw [add_mul, mul_assoc]
    omega
  · apply h₂
    refine mem_siteNbhd_of_dinf_le hp₂ (dinf_comm p x ▸ hd₂) ?_
    have := Nat.mul_le_mul_right (C.L ^ (T.P s).oldOrder (T.n s)) h₆
    simp only [tsub_mul, mul_assoc]
    omega

/-- The local criterion defining the last reset in `eq:through-product`. -/
def ResetsAt (D : T.Geometry 𝔟 R) (s : Fin (R + 1)) (x : Site C.size) : Prop :=
  T.second s.val ∧ x ∈ siteNbhd (D.level s).inside
    ((9 * C.L ^ 𝔟.eMc - 3) * C.L ^ (T.P s).oldOrder (T.n s))

private theorem exists_last_reset (D : T.Geometry 𝔟 R) (r : Fin (R + 1)) (x : Site C.size) :
    ∃ l ≤ r.val, (l = 0 ∨ ∃ s < r, D.ResetsAt s x ∧ l = s.val + 1) ∧
      ∀ s < r, l ≤ s.val → ¬ D.ResetsAt s x := by
  classical
  let I := (Iio r).filter fun s ↦ D.ResetsAt s x
  by_cases h : I.Nonempty
  · obtain ⟨hs, hr⟩ := mem_filter.1 (I.max'_mem h)
    refine ⟨(I.max' h).val + 1, (mem_Iio.1 hs), .inr ⟨_, mem_Iio.1 hs, hr, rfl⟩, ?_⟩
    intro s hsr hl hreset
    have := I.le_max' s (mem_filter.2 ⟨mem_Iio.2 hsr, hreset⟩)
    omega
  · exact ⟨0, Nat.zero_le _, .inl rfl, fun s hs _ h' ↦
      h ⟨s, mem_filter.2 ⟨mem_Iio.2 hs, h'⟩⟩⟩

/-- **From the operations to the product input of `prop:membership-through`.**
Index the fields by the number of completed operations. At a reset use the
estimate of `eq:third-base-reset`. Elsewhere one local link step and the
individual estimate in the later units suffice. In particular no bound on
the sum and no common gauge for the factors are assumed. -/
theorem nonempty_productAt [NeZero N] {E : Type*} {O : ∀ i, D.Operation E i}
    {ρ : EvaluationRadii} {v σ Ktp Cκ : ℝ} {V : ℕ → Config N C.size}
    {F J : ℕ → Form1 N C.size} (hx : x ∈ (D.level r).Y)
    (ha : C.spacing 0 ≤ a) (ha' : a ≤ D.units r x) (hb : 0 < b) (hba : b ≤ a)
    (hβ : β ≤ 1) (hU : IsGField G (V r.val))
    (hρ : ∀ i j, i < j → j ≤ C.k → ρ.ρ₀ j ≤ 3 / 4 * 2 ^ (j - i) * ρ.ρ₀ i)
    (hm : ρ.ρ₀ ((D.level r).m D.large x) ≤ ρ.ρ₀ (T.n r))
    (hK : 0 ≤ Ktp) (hC : 0 ≤ Cκ)
    (hroot : IsLinkFactorAt C.toScales (V 0) (F 0) a b β x ((C.L : ℝ) ^ 2 * T.τ₀ r))
    (hr : ∀ s < r, D.ResetsAt s x →
      IsLinkFactorAt C.toScales (V (s.val + 1)) (F (s.val + 1)) a b β x
        ((C.L : ℝ) ^ 2 * (Ktp * (T.e s * T.w s r))))
    (he : ∀ s < r, ¬ D.ResetsAt s x → (O s).excess x ≤ (O s).nearSource x)
    (hy : ∀ s < r, ¬ D.ResetsAt s x → IsLinkFactorAt C.toScales (V s.val) (J s.val) a b β x
      (Cκ * (a / C.spacing ((D.level s).o x) * (O s).excess x)))
    (hs : ∀ s < r, ¬ D.ResetsAt s x → LocalLinkStep C.toScales G b x
      (V s.val) (V (s.val + 1)) (F s.val) (J s.val) (F (s.val + 1)))
    (hf : T.fieldBound C.L Ktp Cκ v ρ.ρ₀ r ≤ σ) (hσ : σ / 2 ≤ linkProductRadius) :
    Nonempty (ProductAt O ρ v r (V r.val) (F r.val) a b β x σ) := by
  obtain ⟨l, hl, hi, hnr⟩ := exists_last_reset D r x
  obtain ⟨p, hp, hp'⟩ : ∃ p, IsLinkFactorAt C.toScales (V l) (F l) a b β x p ∧
      (p ≤ (C.L : ℝ) ^ 2 * T.τ₀ r ∨ ∃ s < r.val, T.second s ∧
        p ≤ (C.L : ℝ) ^ 2 * (Ktp * (T.e s * T.w s r))) := by
    rcases hi with rfl | ⟨s, hsr, h, rfl⟩
    · exact ⟨_, hroot, .inl le_rfl⟩
    · exact ⟨_, hr s hsr h, .inr ⟨s.val, hsr, h.1, le_rfl⟩⟩
  let n := r.val - l
  have hn : l + n = r.val := Nat.add_sub_of_le hl
  let I (i : Fin n) : Fin (R + 1) := ⟨l + i.val, by omega⟩
  have hI (i : Fin n) : I i < r := by change l + i.val < r.val; omega
  have hI' (i : Fin n) := hnr (I i) (hI i) (Nat.le_add_right _ _)
  let κ : ℕ → ℝ
    | 0 => p
    | i + 1 => if h : i < n then Cκ * (a / C.spacing ((D.level (I ⟨i, h⟩)).o x) *
        (O (I ⟨i, h⟩)).excess x) else 0
  have hk (i) (hi : i < n) : IsLinkFactorAt C.toScales (V (l + i)) (J (l + i))
      a b β x (κ (i + 1)) := by
    simpa only [κ, dite_eq_left hi] using hy _ (hI ⟨i, hi⟩) (hI' _)
  have ha₀ := (C.spacing_pos 0).le.trans ha
  have hk₀ (i) : 0 ≤ κ i := by
    cases i with
    | zero => exact (unitNorm_nonneg ha₀).trans hp.unitNorm_le
    | succ i =>
      by_cases hi : i < n
      · exact (unitNorm_nonneg ha₀).trans (hk i hi).unitNorm_le
      · simp [κ, hi]
  have h := LocalLinkStep.exists_product (V := fun i ↦ V (l + i)) (F := fun i ↦ F (l + i))
    (J := fun i ↦ J (l + i)) (κ := κ) (G := G) hb.le hp hk (fun i hi ↦ by
      simpa only [← Nat.add_assoc] using hs _ (hI ⟨i, hi⟩) (hI' _))
  rw [hn] at h
  obtain ⟨Z, W, hz, hw, hprod, hag⟩ := h
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hσ
  refine ⟨⟨hx, ha₀, ha', hb.le, hρ, hm, Ktp, Cκ, 262144, hK, hC, by norm_num,
    hasTwoFactorBoundAt hU ha hb hba hβ x, n, I, ?_, hI, ?_, fun i ↦ he _ (hI i) (hI' i),
    κ, hk₀, hp', ?_, Z, W, hz, hw, hprod, hag, hf, by linarith, by linarith⟩⟩
  · intro i j hij
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))
  · intro i hxi
    have hnear (k : ℕ) : x ∈ siteNbhd (D.level (I i)).inside k :=
      mem_siteNbhd.2 ⟨x, hxi, by simp [dinf_self]⟩
    exact hI' i ⟨(D.kind _).2 ⟨x, mem_inter.2 ⟨D.Y_subset_X (hI i) hx, hnear _⟩⟩, hnear _⟩
  · intro i
    simp [κ, i.isLt]

/-- All endpoints needed in a later setting whose centre belongs to `Y₃`.
The radius `k` is zero for a restriction and `8 M_c L^h` for a third pair. -/
theorem mem_after_reset (hs : s < r) (hx : x ∈ (D.level r).Y₃)
    (hb : b ≤ D.units r x) (hn : ¬ D.ResetsAt s x) {k : ℕ}
    (hk : (¬ T.second s.val ∧ k = 0) ∨
      (T.second s.val ∧ 6 ≤ C.L ^ 𝔟.eMc ∧ k = 8 * C.L ^ 𝔟.eMc * C.L ^ (T.P s).oldOrder (T.n s)))
    (p) (hp : C.spacing 0 * d1 x p ≤ b) (z) (hz : dinf p z ≤ 2) :
    z ∈ (D.level s).Y₁ \ siteNbhd (D.level s).inside k := by
  refine mem_sdiff.2 ⟨D.mem_Y₁_of_dinf_le_unit_add_two hs hx ?_,
    notMem_after_reset hs ((D.level r).Y₃_subset hx) hb ?_ p hp z hz⟩
  · have h : (dinf x z : ℝ) ≤ d1 x p + 2 := by
      exact_mod_cast (dinf_triangle x p z).trans (Nat.add_le_add (dinf_le_d1 _ _) hz)
    have := mul_le_mul_of_nonneg_left h (C.spacing_pos 0).le
    linarith
  · exact hk.imp_right fun ⟨ht, h₆, he⟩ ↦ ⟨h₆, he, fun h ↦ hn ⟨ht, h⟩⟩

/-- The root contribution to `eq:through-field`. The first bound comes from
`cor:through-layers` on the later domain. For a test below the lattice spacing
the gradient increment hypothesis follows from the first bound alone. -/
theorem ThroughLayers.root_linkFactor [NeZero N] [CompactSpace G.carrier]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : PairSpaceParams N C G} {ρ : EvaluationRadii}
    {g : (D.level 0).Grids} {ν : FlowNumbers} {A Aℝ : Set E} {U : GField G C.size}
    {F : E → Form1 N C.size} {KΛ : ℝ} {V : Fin (R + 1) → Config N C.size}
    (h : D.ThroughLayers g ν A Aℝ U F KΛ P ρ V) {p : E} (hp : p ∈ A)
    (ha : 0 < a) (ha' : a ≤ D.units r x) (hb : 0 < b) (hba : b ≤ a)
    (hy : ∀ z, C.spacing 0 * d1 x z ≤ b → z ∈ (D.level r).Y)
    (hg : ∀ z γ, IsShortest x z γ → C.spacing 0 * d1 x z ≤ b →
      a * b * gradIncrement U.toConfig (F p) x z γ ≤
        T.τ₀ r * (C.spacing 0 * d1 x z / b) ^ β) :
    IsLinkFactorAt C.toScales U.toConfig (F p) a b β x ((C.L : ℝ) ^ 2 * T.τ₀ r) := by
  have h₀ := h.field r p hp x (hy x (by simpa [d1_self] using hb.le))
  have hu := (unitNorm_mono_unit ha.le ha').trans h₀
  have hτ := (unitNorm_nonneg ha.le).trans hu
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hM : C.L ≤ 27 * C.L ^ C.eM := by
    have := 𝔟.eMc_add_two_le
    exact (le_self_pow₀ C.L_pos (by omega : C.eM ≠ 0)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have ht : IsTwoUnitBoundAt C.toScales U.toConfig (F p) a b β x (T.τ₀ r) := ⟨hu, hg⟩
  refine ⟨ht.mono hb.le (le_mul_of_one_le_left hτ (one_le_pow₀ hL)), fun z hz ↦ ?_⟩
  have hd := (div_le_one (((D.level r).smallOld.chainNewSeq D.large).spacingAt_pos x)).2
    (hz.trans (hba.trans ha'))
  rw [spacing_mul_div_spacingAt] at hd
  have h₁ : d1 x z ≤ C.L ^ ((D.level r).smallOld.chainNewSeq D.large).toDomSeq.sc x := by
    have : (0 : ℝ) < C.L := one_pos.trans_le hL
    exact_mod_cast (div_le_one (by positivity)).1 hd
  have h₂ := ((D.level r).smallOld.chainNewSeq D.large).spacingAt_le_mul_spacingAt hM
    (((dinf_comm z x).trans_le (dinf_le_d1 x z)).trans h₁)
  exact (unitNorm_le_sq_mul ha.le (C.spacing_pos _).le hL (ha'.trans h₂)).trans
    (mul_le_mul_of_nonneg_left (h.field r p hp z (hy z hz)) (sq_nonneg _))

end ThroughFormation.Geometry

end CoreLean.WilsonLoop
