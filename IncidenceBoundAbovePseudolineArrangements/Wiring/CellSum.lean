/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Wiring.Pairs
public import IncidenceBoundAbovePseudolineArrangements.Wiring.Wires
public import IncidenceBoundAbovePseudolineArrangements.Wiring.Average
public import IncidenceBoundAbovePseudolineArrangements.Determinant

/-! # The kernel summed over one cell -/

public section

namespace PseudolineNOver3LowerBou.WiringDiagram

open Finset Real IncidenceBoundAbovePseudolineArrangements Harmonic
open scoped ComplexConjugate

/-- Shift the kernel to include the target coefficient on each ordered pair. -/
noncomputable def κ (u v : ℂ) : ℝ := beta + kernel u v

theorem abs_κ {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : |κ u v| ≤ 4 := by
  have h (k : ℕ) := Complex.abs_re_le_norm ((u * conj v)^k)
  simp only [norm_pow, norm_mul, Complex.norm_conj, hu, hv, one_mul, one_pow, abs_le] at h
  have h1 := h 1
  rw [pow_one] at h1
  unfold κ kernel
  rw [abs_le]
  constructor <;> linarith [beta_bounds.1, beta_bounds.2, h 2, h 4, h 5, h 6]


variable {n : ℕ} (W : WiringDiagram n)

/-- The weighted number of ordered pairs of wires in common crossings, with the hat weights `p`
and `q`. -/
@[expose] noncomputable def pairSum (k : ℕ) (w : ℕ → ℝ) (p q : Fin (k + 1)) : ℝ :=
  ∑ s ∈ range W.len, w s * ∑ x ∈ (W.block s).offDiag, hatWeight n k p x.1 * hatWeight n k q x.2

theorem sum_pairSum_mul (k : ℕ) (w : ℕ → ℝ) (g : Fin (k + 1) → Fin (k + 1) → ℝ) :
    ∑ p, ∑ q, W.pairSum k w p q * g p q = ∑ s ∈ range W.len, w s *
      ∑ x ∈ (W.block s).offDiag, ∑ p, ∑ q, hatWeight n k p x.1 * hatWeight n k q x.2 * g p q := by
  simp only [pairSum, sum_mul, mul_sum]
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem sum_pairSum (k : ℕ) (w : ℕ → ℝ) :
    ∑ p, ∑ q, W.pairSum k w p q
      = ∑ s ∈ range W.len, w s * ∑ _x ∈ (W.block s).offDiag, (1 : ℝ) := by
  have h := W.sum_pairSum_mul k w fun _ _ => 1
  simp only [mul_one] at h
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [← mul_sum, sum_hatWeight, mul_one]

theorem pairSum_nonneg {k : ℕ} {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) (p q : Fin (k + 1)) :
    0 ≤ W.pairSum k w p q :=
  sum_nonneg fun s _ => mul_nonneg (hw s) (sum_nonneg fun _ _ =>
    mul_nonneg (hatWeight_nonneg _ _ _) (hatWeight_nonneg _ _ _))

theorem abs_sum_pairing_le {k : ℕ} {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) (p q : Fin (k + 1)) :
    |∑ s ∈ range W.len, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s|
      ≤ W.pairSum k w p q := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw s)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_))
    (hw s)
  have := mul_nonneg (hatWeight_nonneg k p x.1) (hatWeight_nonneg k q x.2)
  split_ifs
  · rw [abs_of_nonneg this]
  · rw [abs_neg, abs_of_nonneg this]

/-- On a cell with nearly affine sums the kernel sum is small for well chosen angles. -/
theorem exists_angles {k : ℕ} (hk : 0 < k)
    {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) {A e : ℝ} (hA : 0 ≤ A) (α β : Fin (k + 1) → ℝ)
    (h : ∀ p q, |∑ s ∈ range W.len, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s
      - (α p * β q - β p * α q) * A| ≤ e) :
    ∃ θ : Fin (k + 1) → ℂ, (∀ i, ‖θ i‖ = 1) ∧ ∑ p, ∑ q, W.pairSum k w p q * κ (θ p) (θ q)
      ≤ 8 * ∑ s ∈ range W.len, w s * ∑ x ∈ (W.block s).offDiag,
          (if |slope x.1 - slope x.2| < 2 / k then 1 else 0 : ℝ) + 4 * ((k : ℝ) + 1) ^ 2 * e := by
  obtain ⟨θ, hu, hd⟩ := determinant_inequality (fun i => (⟨α i, β i⟩ : ℂ))
  refine ⟨θ, hu, ?_⟩
  have h1 : ∑ p, ∑ q, |α p * β q - β p * α q| * κ (θ p) (θ q) ≤ 0 := by
    simp only [area] at hd
    simp only [κ, mul_add, sum_add_distrib, ← sum_mul]
    linarith
  have h2 := W.sum_defect_le hk hw W.len
  have term : ∀ p q, W.pairSum k w p q * κ (θ p) (θ q)
      ≤ 4 * (W.pairSum k w p q
          - |∑ s ∈ range W.len, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s|)
        + 4 * e + A * (|α p * β q - β p * α q| * κ (θ p) (θ q)) := by
    intro p q
    have a1 := W.abs_sum_pairing_le hw p q
    have a2 := h p q
    have a3 := abs_le.1 (abs_κ (hu p) (hu q))
    have a4 := abs_abs_sub_abs_le (∑ s ∈ range W.len, w s *
      W.pairing (hatWeight n k p) (hatWeight n k q) s) ((α p * β q - β p * α q) * A)
    rw [abs_mul _ A, abs_of_nonneg hA] at a4
    have a5 := abs_le.1 (a4.trans a2)
    set c := κ (θ p) (θ q)
    set j := |∑ s ∈ range W.len, w s * W.pairing (hatWeight n k p) (hatWeight n k q) s|
    set d := |α p * β q - β p * α q|
    have b1 : (W.pairSum k w p q - j) * c ≤ (W.pairSum k w p q - j) * 4 :=
      mul_le_mul_of_nonneg_left a3.2 (sub_nonneg.2 a1)
    have b2 : (j - d * A) * c ≤ 4 * e := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul (abs_le.2 a3) (abs_le.2 a5) (abs_nonneg _) (by norm_num)
    linarith
  refine (sum_le_sum fun p _ => sum_le_sum fun q _ => term p q).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have h3 : A * ∑ p, ∑ q, |α p * β q - β p * α q| * κ (θ p) (θ q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hA h1
  have h4 : ∑ _p : Fin (k + 1), ∑ _q : Fin (k + 1), e = ((k : ℝ) + 1) ^ 2 * e := by
    simp; ring
  simp only [pairSum] at h2 ⊢
  rw [h4]
  linarith

/-- On every cell, for every ρ > 0, the kernel sum is at most four times the weighted number of
ordered pairs with slopes closer than ρ, plus 8/ρ times the weighted slope area. -/
theorem kernel_sum_le {k : ℕ}
    {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) (θ : Fin (k + 1) → ℂ) (hu : ∀ i, ‖θ i‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ p, ∑ q, W.pairSum k w p q * κ (θ p) (θ q)
      ≤ 4 * ∑ s ∈ range W.len, w s * ∑ x ∈ (W.block s).offDiag,
          (if |slope x.1 - slope x.2| < ρ then 1 else 0 : ℝ)
        + 8 / ρ * ∑ s ∈ range W.len, w s * W.pairing (fun _ => 1) slope s := by
  have h1 : ∑ p, ∑ q, W.pairSum k w p q * κ (θ p) (θ q)
      ≤ ∑ p, ∑ q, 4 * W.pairSum k w p q := by
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    have a3 := abs_le.1 (abs_κ (hu p) (hu q))
    have := mul_le_mul_of_nonneg_left a3.2 (W.pairSum_nonneg hw p q)
    linarith
  refine h1.trans ?_
  simp only [← mul_sum]
  rw [W.sum_pairSum k w]
  have h2 : ∑ s ∈ range W.len, w s * ∑ _x ∈ (W.block s).offDiag, (1 : ℝ)
      ≤ ∑ s ∈ range W.len, (w s * ∑ x ∈ (W.block s).offDiag,
          (if |slope x.1 - slope x.2| < ρ then 1 else 0 : ℝ)
        + 2 / ρ * (w s * W.pairing (fun _ => 1) slope s)) := by
    refine sum_le_sum fun s _ => ?_
    have := mul_le_mul_of_nonneg_left (W.sum_one_le hρ s) (hw s)
    refine this.trans (le_of_eq ?_)
    ring
  rw [sum_add_distrib, ← mul_sum] at h2
  have e : 8 / ρ * ∑ s ∈ range W.len, w s * W.pairing (fun _ => 1) slope s
      = 4 * (2 / ρ * ∑ s ∈ range W.len, w s * W.pairing (fun _ => 1) slope s) := by ring
  rw [e]
  linarith

/-- The lower estimate of §4, including the signed multiplicity term. -/
@[expose] noncomputable def charge (m : ℕ) : ℝ :=
  beta * ((m : ℝ) * (m - 1)) + 126/1000 * (3 - m) - m

theorem block_bound (B : Finset (Fin n)) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hm : 2 ≤ B.card) : charge B.card ≤ ∑ p ∈ B.offDiag, κ (z p.1) (z p.2) := by
  let e := B.equivFin.symm
  let f := fun i => z (e i)
  have h := local_inequality hm f (fun i => hz _)
  have eq : (∑ p ∈ (univ : Finset (Fin B.card)).offDiag, κ (f p.1) (f p.2)) =
      ∑ p ∈ B.offDiag, κ (z p.1) (z p.2) := by
    refine sum_bij (fun p _ => ((e p.1).val, (e p.2).val)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      exact mem_offDiag.mpr ⟨(e p.1).property, (e p.2).property, fun he =>
        (mem_offDiag.mp hp).2.2 (e.injective (Subtype.ext he))⟩
    · intro x _ y _ hxy
      exact Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst hxy)))
        (e.injective (Subtype.ext (congrArg Prod.snd hxy)))
    · rintro ⟨i,j⟩ hp
      obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp hp
      refine ⟨(e.symm ⟨i,hi⟩, e.symm ⟨j,hj⟩), mem_offDiag.mpr
        ⟨mem_univ _,mem_univ _, fun he => hn (congrArg Subtype.val (e.symm.injective he))⟩, ?_⟩
      simp
  rw [← eq]
  simp only [κ, sum_add_distrib, sum_const, offDiag_card, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (show B.card ≤ B.card * B.card by nlinarith), Nat.cast_mul]
  unfold charge
  linarith

/-- Average independently within each crossing, then sum the partition weights. -/
theorem le_sum_kernel {M : ℕ}
    {ι : Type*} (T : Finset ι) (w : ι → ℕ → ℝ) (hw : ∀ Q s, 0 ≤ w Q s)
    (hw1 : ∀ s < W.len, ∑ Q ∈ T, w Q s = if W.mult s ≤ M then 1 else 0)
    {k : ℕ} (θ : ι → Fin (k + 1) → ℂ) (hθ : ∀ Q i, ‖θ Q i‖ = 1) :
    (∑ s ∈ range W.len, if W.mult s ≤ M then charge (W.mult s) else 0)
      ≤ ∑ Q ∈ T, ∑ p, ∑ q, W.pairSum k (w Q) p q * κ (θ Q p) (θ Q q) := by
  rw [sum_congr rfl fun Q _ => W.sum_pairSum_mul k (w Q) _, sum_comm]
  refine sum_le_sum fun s hs => ?_
  have h2 := W.two_le_mult (mem_range.1 hs)
  set b := charge (W.mult s)
  have h3 : ∀ Q, b ≤ ∑ x ∈ (W.block s).offDiag, ∑ p, ∑ q,
      hatWeight n k p x.1 * hatWeight n k q x.2 * κ (θ Q p) (θ Q q) := by
    intro Q
    refine le_average (μ := fun i p => hatWeight n k p i) (fun i p => hatWeight_nonneg k p i)
      (fun i => sum_hatWeight k i) (fun p q => κ (θ Q p) (θ Q q)) (W.block s) fun P => ?_
    have := block_bound (W.block s) (fun i => θ Q (P i)) (fun i => hθ Q _)
      (by rw [W.card_block]; exact h2)
    rwa [W.card_block] at this
  calc _ = ∑ Q ∈ T, w Q s * b := by
          rw [← sum_mul, hw1 s (mem_range.mp hs)]
          split <;> simp
    _ ≤ _ := sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (h3 Q) (hw Q s)

end PseudolineNOver3LowerBou.WiringDiagram
