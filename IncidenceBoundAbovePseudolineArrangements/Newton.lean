/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Energy

/-!
# Power sums for small tuples

We expand the needed Newton identities directly. For unit points with
product one the complementary elementary symmetric functions are conjugate.
-/

public section
namespace IncidenceBoundAbovePseudolineArrangements.Harmonic
open Complex
open scoped ComplexConjugate

private theorem complement {x y : ℂ} (hx : ‖x‖ = 1) (h : x*y = 1) : conj x = y := by
  apply mul_left_cancel₀ (show x ≠ 0 by intro he; simp [he] at hx)
  rw [h, unit_conj hx]

set_option maxHeartbeats 2500000 in
theorem newton3 (P : ℕ → ℂ) (a b c : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hp : a*b*c = 1)
    (hP : ∀ k, P k = a^k + b^k + c^k) :
    let p := P 1
    P 2 = p^2 - 2*conj p ∧
    P 4 = p^4 - 4*p^2*conj p + 2*conj p^2 + 4*p ∧
    P 5 = p^5 - 5*p^3*conj p + 5*p*conj p^2 + 5*p^2 - 5*conj p ∧
    P 6 = p^6 - 6*p^4*conj p + 9*p^2*conj p^2 - 2*conj p^3 + 6*p^3 - 12*conj p*p + 3 := by
  intro p
  have hpc : conj p = a*b + a*c + b*c := by
    unfold p
    rw [hP]
    simp only [pow_one, map_add]
    have k0 : conj (a) = b*c := by
      apply complement (by simp [ha])
      calc
        _ = a*b*c := by ring
        _ = 1 := hp
    have k1 : conj (b) = a*c := by
      apply complement (by simp [hb])
      calc
        _ = a*b*c := by ring
        _ = 1 := hp
    have k2 : conj (c) = a*b := by
      apply complement (by simp [hc])
      calc
        _ = a*b*c := by ring
        _ = 1 := hp
    rw [k0, k1, k2]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      P 2 = p^2 - 2*(a*b + a*c + b*c) := by
        unfold p
        rw [hP, hP]
        ring
      _ = _ := by simp only [hpc]
  · calc
      P 4 = p^4 - 4*p^2*(a*b + a*c + b*c) + 2*(a*b + a*c + b*c)^2 + 4*p*(a*b*c) := by
        unfold p
        rw [hP, hP]
        ring
      _ = _ := by simp only [hpc, hp, mul_one]
  · calc
      P 5 = p^5 - 5*p^3*(a*b + a*c + b*c) + 5*p*(a*b + a*c + b*c)^2 + 5*p^2*(a*b*c) - 5*(a*b + a*c + b*c)*(a*b*c) := by
        unfold p
        rw [hP, hP]
        ring
      _ = _ := by simp only [hpc, hp, mul_one]
  · calc
      P 6 = p^6 - 6*p^4*(a*b + a*c + b*c) + 9*p^2*(a*b + a*c + b*c)^2 - 2*(a*b + a*c + b*c)^3 + 6*p^3*(a*b*c) - 12*(a*b + a*c + b*c)*p*(a*b*c) + 3*(a*b*c)^2 := by
        unfold p
        rw [hP, hP]
        ring
      _ = _ := by simp only [hpc, hp, one_pow, mul_one]

set_option maxHeartbeats 2500000 in
theorem newton4 (P : ℕ → ℂ) (a b c d : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hp : a*b*c*d = 1)
    (hP : ∀ k, P k = a^k + b^k + c^k + d^k) :
    let p := P 1
    let q := a*b + a*c + a*d + b*c + b*d + c*d
    P 2 = p^2 - 2*q ∧
    P 4 = p^4 - 4*p^2*q + 2*q^2 + 4*p*conj p - 4 ∧
    conj q = q := by
  intro p q
  have hpc : conj p = a*b*c + a*b*d + a*c*d + b*c*d := by
    unfold p
    rw [hP]
    simp only [pow_one, map_add]
    have k0 : conj (a) = b*c*d := by
      apply complement (by simp [ha])
      calc
        _ = a*b*c*d := by ring
        _ = 1 := hp
    have k1 : conj (b) = a*c*d := by
      apply complement (by simp [hb])
      calc
        _ = a*b*c*d := by ring
        _ = 1 := hp
    have k2 : conj (c) = a*b*d := by
      apply complement (by simp [hc])
      calc
        _ = a*b*c*d := by ring
        _ = 1 := hp
    have k3 : conj (d) = a*b*c := by
      apply complement (by simp [hd])
      calc
        _ = a*b*c*d := by ring
        _ = 1 := hp
    rw [k0, k1, k2, k3]
    ring
  have hqc : conj q = a*b + a*c + a*d + b*c + b*d + c*d := by
    unfold q
    simp only [map_add]
    have k0 : conj (a*b) = c*d := by
      apply complement (by simp [ha, hb])
      calc
        _ = a*b*c*d := by ring
        _ = 1 := hp
    have k1 : conj (a*c) = b*d := by
      apply complement (by simp [ha, hc])
      calc
        _ = a*b*c*d := by ring
        _ = 1 := hp
    have k2 : conj (a*d) = b*c := by
      apply complement (by simp [ha, hd])
      calc
        _ = a*b*c*d := by ring
        _ = 1 := hp
    have k3 : conj (b*c) = a*d := by
      apply complement (by simp [hb, hc])
      calc
        _ = a*b*c*d := by ring
        _ = 1 := hp
    have k4 : conj (b*d) = a*c := by
      apply complement (by simp [hb, hd])
      calc
        _ = a*b*c*d := by ring
        _ = 1 := hp
    have k5 : conj (c*d) = a*b := by
      apply complement (by simp [hc, hd])
      calc
        _ = a*b*c*d := by ring
        _ = 1 := hp
    rw [k0, k1, k2, k3, k4, k5]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold p q
    rw [hP, hP]
    ring
  · calc
      P 4 = p^4 - 4*p^2*q + 2*q^2 + 4*p*(a*b*c + a*b*d + a*c*d + b*c*d) - 4*(a*b*c*d) := by
        unfold p q
        rw [hP, hP]
        ring
      _ = _ := by simp only [hpc, hp, mul_one]
  · exact hqc

set_option maxHeartbeats 2500000 in
theorem newton5 (P : ℕ → ℂ) (a b c d e : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (he : ‖e‖ = 1)
    (hp : a*b*c*d*e = 1)
    (hP : ∀ k, P k = a^k + b^k + c^k + d^k + e^k) :
    let p := P 1
    let q := a*b + a*c + a*d + a*e + b*c + b*d + b*e + c*d + c*e + d*e
    P 2 = p^2 - 2*q ∧
    P 5 = p^5 - 5*p^3*q + 5*p*q^2 + 5*p^2*conj q - 5*q*conj q - 5*p*conj p + 5 := by
  intro p q
  have hpc : conj p = a*b*c*d + a*b*c*e + a*b*d*e + a*c*d*e + b*c*d*e := by
    unfold p
    rw [hP]
    simp only [pow_one, map_add]
    have k0 : conj (a) = b*c*d*e := by
      apply complement (by simp [ha])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k1 : conj (b) = a*c*d*e := by
      apply complement (by simp [hb])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k2 : conj (c) = a*b*d*e := by
      apply complement (by simp [hc])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k3 : conj (d) = a*b*c*e := by
      apply complement (by simp [hd])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k4 : conj (e) = a*b*c*d := by
      apply complement (by simp [he])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    rw [k0, k1, k2, k3, k4]
    ring
  have hqc : conj q = a*b*c + a*b*d + a*b*e + a*c*d + a*c*e + a*d*e + b*c*d + b*c*e + b*d*e + c*d*e := by
    unfold q
    simp only [map_add]
    have k0 : conj (a*b) = c*d*e := by
      apply complement (by simp [ha, hb])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k1 : conj (a*c) = b*d*e := by
      apply complement (by simp [ha, hc])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k2 : conj (a*d) = b*c*e := by
      apply complement (by simp [ha, hd])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k3 : conj (a*e) = b*c*d := by
      apply complement (by simp [ha, he])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k4 : conj (b*c) = a*d*e := by
      apply complement (by simp [hb, hc])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k5 : conj (b*d) = a*c*e := by
      apply complement (by simp [hb, hd])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k6 : conj (b*e) = a*c*d := by
      apply complement (by simp [hb, he])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k7 : conj (c*d) = a*b*e := by
      apply complement (by simp [hc, hd])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k8 : conj (c*e) = a*b*d := by
      apply complement (by simp [hc, he])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    have k9 : conj (d*e) = a*b*c := by
      apply complement (by simp [hd, he])
      calc
        _ = a*b*c*d*e := by ring
        _ = 1 := hp
    rw [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9]
    ring
  refine ⟨?_, ?_⟩
  · unfold p q
    rw [hP, hP]
    ring
  · calc
      P 5 = p^5 - 5*p^3*q + 5*p*q^2 + 5*p^2*(a*b*c + a*b*d + a*b*e + a*c*d + a*c*e + a*d*e + b*c*d + b*c*e + b*d*e + c*d*e) - 5*q*(a*b*c + a*b*d + a*b*e + a*c*d + a*c*e + a*d*e + b*c*d + b*c*e + b*d*e + c*d*e) - 5*p*(a*b*c*d + a*b*c*e + a*b*d*e + a*c*d*e + b*c*d*e) + 5*(a*b*c*d*e) := by
        unfold p q
        rw [hP, hP]
        ring
      _ = _ := by simp only [hpc, hqc, hp, mul_one]

end IncidenceBoundAbovePseudolineArrangements.Harmonic
