/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Wiring.Order
public import IncidenceBoundAbovePseudolineArrangements.Wiring.CellSum
public import IncidenceBoundAbovePseudolineArrangements.Wiring.Cells
public import IncidenceBoundAbovePseudolineArrangements.Wiring.Mesh
public import IncidenceBoundAbovePseudolineArrangements.Wiring.Wires
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The truncated incidence estimate on a wiring diagram -/

public section

namespace PseudolineNOver3LowerBou

open Finset Real WiringDiagram

private theorem sum_cells_near {n : ℕ} (W : WiringDiagram n) {ι : Type*} (T : Finset ι)
    (w : ι → ℕ → ℝ) (hw1 : ∀ s < W.len, ∑ Q ∈ T, w Q s ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ Q ∈ T, ∑ s ∈ range W.len, w Q s * ∑ x ∈ (W.block s).offDiag,
      (if |slope x.1 - slope x.2| < ρ then 1 else 0 : ℝ) ≤ 2 * ρ * (n : ℝ) ^ 2 := by
  rw [sum_comm]
  simp only [← sum_mul]
  refine le_trans (b := ∑ s ∈ range W.len, ∑ x ∈ (W.block s).offDiag,
      (if |slope x.1 - slope x.2| < ρ then 1 else 0 : ℝ)) (sum_le_sum fun s hs =>
        mul_le_of_le_one_left (sum_nonneg fun _ _ => by split <;> norm_num)
          (hw1 s (mem_range.mp hs))) ?_
  rw [W.sum_offDiag_block]
  exact sum_near_le hρ

private theorem sum_kernel_le {n : ℕ} (W : WiringDiagram n) {k N M : ℕ} (hk : 0 < k)
    (hN : 0 < N) (hNn : N ≤ n) (hM : ∑ s ∈ range W.len, (if M < W.mult s then (W.mult s : ℝ) else 0) ≤ 2*n) (hMN : M * N ≤ n)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) {bad : Finset (ℕ × ℕ)}
    (hbad : bad ⊆ range (N + 1) ×ˢ range (N + 1)) (hcard : (bad.card : ℝ) ≤ ε * (N : ℝ) ^ 2)
    (hgood : ∀ Q ∈ range (N + 1) ×ˢ range (N + 1), Q ∉ bad → ∃ γ α β : Fin (k + 1) → ℝ,
      (∀ p, |α p| ≤ 2 * (2 * k) + 1) ∧ (∀ p, |β p| ≤ 2 * (2 * k) + 1) ∧
      ∀ c ≤ n, ∀ s ≤ W.len, |(c : ℝ) / n - Q.1 / N| ≤ 3 / N →
        |W.below slope c s / n - Q.2 / N| ≤ 3 / N →
        ∀ p, |W.below (hatWeight n k p) c s - (γ p + α p * c + β p * W.below slope c s)|
          ≤ ε * n / N) :
    ∃ (w : ℕ × ℕ → ℕ → ℝ) (θ : ℕ × ℕ → Fin (k + 1) → ℂ), (∀ Q i, ‖θ Q i‖ = 1) ∧ (∀ Q s, 0 ≤ w Q s) ∧
      (∀ s < W.len, ∑ Q ∈ range (N + 1) ×ˢ range (N + 1), w Q s = if W.mult s ≤ M then 1 else 0) ∧
      ∑ Q ∈ range (N + 1) ×ˢ range (N + 1),
        ∑ p, ∑ q, W.pairSum k (w Q) p q * κ (θ Q p) (θ Q q)
      ≤ 32 / k * (n : ℝ) ^ 2 + 8 * ρ * (n : ℝ) ^ 2 + 240 * ε / ρ * (n : ℝ) ^ 2
        + 4 * ((k : ℝ) + 1) ^ 2 * (24 * (2 * (2 * k) + 1) ^ 2 * (N * M * n)
          + 48 * (2 * (2 * k) + 1) * ε * (n : ℝ) ^ 2) := by
  classical
  obtain ⟨w, D, R, hw, hw1, hD, hR, hDs, hRs, hA, hcell⟩ := W.exists_cells hN hNn hM hMN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hN.trans_le hNn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set T := range (N + 1) ×ˢ range (N + 1) with hT
  set C : ℝ := 2 * (2 * k) + 1 with hC
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  set η : ℝ := ε * n / N with hη
  have hη0 : 0 ≤ η := by positivity
  let A : ℕ × ℕ → ℝ := fun Q => ∑ s ∈ range W.len, w Q s * W.pairing (fun _ => 1) slope s
  let near : ℝ → ℕ × ℕ → ℝ := fun r Q => ∑ s ∈ range W.len, w Q s *
    ∑ x ∈ (W.block s).offDiag, (if |slope x.1 - slope x.2| < r then 1 else 0 : ℝ)
  have hA0 : ∀ Q, 0 ≤ A Q := fun Q =>
    sum_nonneg fun s _ => mul_nonneg (hw Q s) (W.pairing_slope_nonneg s)
  have hnear0 : ∀ r Q, 0 ≤ near r Q := fun r Q =>
    sum_nonneg fun s _ => mul_nonneg (hw Q s) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have h1 : ∀ Q, ∃ θ : Fin (k + 1) → ℂ, (∀ i, ‖θ i‖ = 1) ∧ (Q ∈ T →
      ∑ p, ∑ q, W.pairSum k (w Q) p q * κ (θ p) (θ q)
        ≤ 8 * near (2 / k) Q + 4 * near ρ Q
          + 4 * ((k : ℝ) + 1) ^ 2 * (3 * C ^ 2 * D Q + 4 * C * η * R Q)
          + if Q ∈ bad then 8 / ρ * A Q else 0) := by
    intro Q
    have p1 := hnear0 (2 / k) Q
    have p2 := hnear0 ρ Q
    have p3 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (3 * C ^ 2 * D Q + 4 * C * η * R Q) := by
      have := hD Q
      have := hR Q
      positivity
    by_cases hQ : Q ∈ T
    · by_cases hb : Q ∈ bad
      · refine ⟨fun _ => 1, fun _ => norm_one, fun _ => ?_⟩
        have := W.kernel_sum_le (hw Q) (fun _ : Fin (k + 1) => 1) (fun _ => norm_one) hρ
        rw [ite_eq_left hb]
        simp only [near, A] at *
        linarith
      · obtain ⟨γ, α, β, hα, hβ, happ⟩ := hgood Q hQ hb
        have h2 := hcell (fun p => hatWeight n k p) hC1 hη0 (fun p i => abs_hatWeight_le k p i)
          (fun p i l => (abs_hatWeight_sub_le k p i l).trans
            (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (abs_nonneg _))) Q γ α β hα hβ happ
        obtain ⟨θ, hu, hθ⟩ := W.exists_angles hk (hw Q) (hA0 Q) α β h2
        refine ⟨θ, hu, fun _ => ?_⟩
        rw [ite_eq_right hb]
        simp only [near] at *
        linarith
    · exact ⟨fun _ => 1, fun _ => norm_one, fun h => absurd h hQ⟩
  choose θ hu hθ using h1
  refine ⟨w, θ, hu, hw, hw1, (sum_le_sum fun Q hQ => hθ Q hQ).trans ?_⟩
  have hwle : ∀ s < W.len, ∑ Q ∈ T, w Q s ≤ 1 := by
    intro s hs
    rw [hw1 s hs]
    split <;> norm_num
  have s1 : ∑ Q ∈ T, near (2 / k) Q ≤ 2 * (2 / k) * (n : ℝ) ^ 2 :=
    sum_cells_near W T w hwle (by positivity)
  have s2 : ∑ Q ∈ T, near ρ Q ≤ 2 * ρ * (n : ℝ) ^ 2 := sum_cells_near W T w hwle hρ
  have s3 : ∑ Q ∈ T, (if Q ∈ bad then 8 / ρ * A Q else 0) ≤ 240 * ε / ρ * (n : ℝ) ^ 2 := by
    rw [sum_ite_mem, inter_eq_right.2 hbad, ← mul_sum]
    have h2 : ∑ Q ∈ bad, A Q ≤ bad.card * (30 * (n : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
      rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun Q _ => hA Q
    have h3 : bad.card * (30 * (n : ℝ) ^ 2 / (N : ℝ) ^ 2) ≤ 30 * ε * (n : ℝ) ^ 2 := by
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
      field_simp
    refine (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)).trans (le_of_eq ?_)
    ring
  have s4 : 3 * C ^ 2 * ∑ Q ∈ T, D Q + 4 * C * η * ∑ Q ∈ T, R Q
      ≤ 24 * C ^ 2 * (N * M * n) + 48 * C * ε * (n : ℝ) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left hDs (by positivity : 0 ≤ 3 * C ^ 2)
    have h3 : ∑ Q ∈ T, R Q ≤ 12 * N * n := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have := mul_le_mul_of_nonneg_right this hn'.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * C * η)
    have h5 : 4 * C * η * (12 * N * n) = 48 * C * ε * (n : ℝ) ^ 2 := by
      rw [hη]; field_simp; ring
    linarith
  have s5 := mul_le_mul_of_nonneg_left s4 (by positivity : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2)
  simp only [sum_add_distrib, ← mul_sum]
  have e1 : 8 * (2 * (2 / (k : ℝ)) * (n : ℝ) ^ 2) = 32 / k * (n : ℝ) ^ 2 := by ring
  linarith

/-- A uniform cutoff and grid error for the small crossings. -/
theorem truncated_wiring {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (W : WiringDiagram n),
      3 ≤ n → 2 ≤ δ * n →
      (∑ s ∈ range W.len, (if ⌊δ*n⌋₊ < W.mult s then (W.mult s : ℝ) else 0)) ≤ 2*n →
      (∑ s ∈ range W.len, if W.mult s ≤ ⌊δ*n⌋₊ then charge (W.mult s) else 0) ≤ η*n^2 := by
  let β := min η 1
  have hβ : 0 < β := lt_min hη one_pos
  have hβ1 : β ≤ 1 := min_le_right _ _
  obtain ⟨k, hk⟩ := exists_nat_gt (32000 / β)
  have hk' : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hk'
  set C : ℝ := 2 * (2 * k) + 1 with hC
  have hC0 : 0 < C := by positivity
  let ρ : ℝ := β / 8000
  have hρ : 0 < ρ := by positivity
  let ε : ℝ := min (β / (192000 * ((k : ℝ) + 1) ^ 2 * C)) (β / 1000 * ρ / 240)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_affine_cells (k + 1) (L := 2 * k) (by positivity) hε
  let δ : ℝ := min (β / 1000) (β / (96000 * ((k : ℝ) + 1) ^ 2 * C ^ 2 * (N₀ + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδβ : δ ≤ β / 1000 := min_le_left _ _
  have hδ2 : 96000 * ((k : ℝ) + 1) ^ 2 * C ^ 2 * (N₀ + 1) * δ ≤ β := by
    have := min_le_right (β / 1000) (β / (96000 * ((k : ℝ) + 1) ^ 2 * C ^ 2 * (N₀ + 1)))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  refine ⟨δ, hδ, fun n W hn hδn hW => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  suffices (∑ s ∈ range W.len, if W.mult s ≤ ⌊δ*n⌋₊ then charge (W.mult s) else 0) ≤
      β / 200 * n^2 from this.trans (mul_le_mul_of_nonneg_right
        (by linarith [show β ≤ η from min_le_left _ _]) (sq_nonneg _))
  ·
    obtain ⟨N, hNN, hN, bad, hbad, hcard, hgood⟩ := hN₀ W (hatWeight n k) (by omega)
      (abs_hatWeight_le k) (abs_hatWeight_sub_le k)
    let M : ℕ := ⌊δ * n⌋₊
    have hMδ : (M : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
    have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
    have hNr : (N : ℝ) ≤ N₀ + 1 := by
      have : (N : ℝ) ≤ N₀ := by exact_mod_cast hNN
      linarith
    have hNδ : 96000 * ((k : ℝ) + 1) ^ 2 * C ^ 2 * (N * δ) ≤ β := by
      refine le_trans ?_ hδ2
      rw [mul_assoc _ ((N₀ : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNr hδ.le) (by positivity)
    have hNM : (N : ℝ) * M * n ≤ N * δ * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hMδ (by positivity : (0 : ℝ) ≤ N * n)
      linarith
    have hbig : 1 ≤ 96000 * ((k : ℝ) + 1) ^ 2 * C ^ 2 := by
      have a1 : 1 ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have a2 : 1 ≤ C ^ 2 := one_le_pow₀ (by rw [hC]; linarith)
      have := one_le_mul_of_one_le_of_one_le a1 a2
      linarith
    have hNδ1 : N * δ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ N * δ)
      linarith
    have hMN : M * N ≤ n := by
      have h1 := mul_le_mul_of_nonneg_left hMδ (Nat.cast_nonneg (α := ℝ) N)
      have h2 := mul_le_mul_of_nonneg_right hNδ1 hn'.le
      exact_mod_cast (by linarith : (M : ℝ) * N ≤ n)
    have hNn : N ≤ n := (Nat.le_mul_of_pos_left N hM1).trans hMN
    obtain ⟨w, θ, hu, hw, hw1, hup⟩ := sum_kernel_le W hk0 hN hNn hW hMN hε hρ hbad hcard hgood
    refine ((W.le_sum_kernel _ w hw hw1 θ hu).trans hup).trans ?_
    · have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      have e1 : 32 / (k : ℝ) ≤ β / 1000 := by
        rw [div_le_iff₀ hk']
        have := (div_lt_iff₀ hβ).1 hk
        linarith
      have e2 : 240 * ε / ρ ≤ β / 1000 := by
        rw [div_le_iff₀ hρ]
        have : ε ≤ β / 1000 * ρ / 240 := min_le_right _ _
        linarith
      have e3 : 192000 * ((k : ℝ) + 1) ^ 2 * C * ε ≤ β := by
        have := min_le_left (β / (192000 * ((k : ℝ) + 1) ^ 2 * C)) (β / 1000 * ρ / 240)
        rwa [le_div_iff₀ (by positivity), mul_comm] at this
      have f1 := mul_le_mul_of_nonneg_right e1 hn2
      have f2 := mul_le_mul_of_nonneg_right e2 hn2
      have f3 := mul_le_mul_of_nonneg_right e3 hn2
      have f4 := mul_le_mul_of_nonneg_right hNδ hn2
      have f5 := mul_le_mul_of_nonneg_left hNM
        (by positivity : 0 ≤ 96 * ((k : ℝ) + 1) ^ 2 * C ^ 2)
      have f6 : 8 * ρ = β / 1000 := by simp only [ρ]; ring
      rw [f6]
      linarith

end PseudolineNOver3LowerBou
