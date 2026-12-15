import Mathlib

open Finset

def goldbachCount (n : ℕ) : ℕ :=
  ((Finset.range (n / 2 + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card

def splineDelta (i : ℕ) (n : ℕ) : ℤ :=
  (goldbachCount (n + 6 * i) : ℤ) - (goldbachCount n : ℤ)

theorem spline_step_positivity (i : ℕ) (n : ℕ) (h_delta : splineDelta i n > 0) :
    goldbachCount (n + 6 * i) > goldbachCount n ∧ goldbachCount (n + 6 * i) > 0 := by
  unfold splineDelta at h_delta
  constructor
  · linarith
  · linarith

def IsValidSplineSegment (i : ℕ) (a : ℕ) (b : ℕ) : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → a ≤ n → n ≤ b → splineDelta i n > 0

theorem primorial_spline_monotonicity (a : ℕ) (h_large : a ≥ 4) :
    ∃ (i b : ℕ), b > a ∧ IsValidSplineSegment i a b := by
  sorry
