import OMAReductions.R_oeis_a387940_R2

/-!
# A387940: restrict the prime-gap hypothesis to uncovered inputs

The finite initial range is separated from the cases where `2*n+1`
is already a squarefree semiprime.
-/

-- Credit: @eamuratareq-sys
namespace OMA.R_oeis_a387940_R3

def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 1 ≤ n →
  ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n ^ 2 + k)

def H2 : Prop := ∀ n : ℕ, 300 < n →
  ¬ (Squarefree (2*n + 1) ∧ (2*n + 1).IsSemiprime) →
  ∃ p : ℕ, p.Prime ∧ (p + 2*n).Prime

def hasWitness (n : ℕ) : Prop :=
  ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n ^ 2 + k)

noncomputable def witnessExceptions (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n => ¬ hasWitness n

noncomputable def primeDifferenceExceptions (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter fun d =>
    Even d ∧ ¬ ∃ p : ℕ, p.Prime ∧ (p + d).Prime

/-- Inputs for which neither of the two witness constructions applies. -/
noncomputable def uncoveredInputs (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n =>
    ¬ (Squarefree (2*n + 1) ∧ (2*n + 1).IsSemiprime) ∧
    ¬ ∃ p : ℕ, p.Prime ∧ (p + 2*n).Prime

/-- The earlier equivalence identifies the exceptional inputs exactly. -/
theorem witnessExceptions_eq_uncoveredInputs (N : ℕ) :
    witnessExceptions N = uncoveredInputs N := by
  classical
  ext n
  simp only [witnessExceptions, uncoveredInputs, Finset.mem_filter]
  constructor
  · rintro ⟨hn, hw⟩
    refine ⟨hn, ?_, ?_⟩
    · intro hs
      exact hw (OMA.R_oeis_a387940_R2.fromNextSquare n hs.1 hs.2)
    · rintro ⟨p, hp, hq⟩
      exact hw (OMA.R_oeis_a387940_R2.fromPrimeGap n p
        (by have := (Finset.mem_Icc.mp hn).1; omega) hp hq)
  · rintro ⟨hn, hs, hp⟩
    refine ⟨hn, ?_⟩
    intro hw
    have h := (OMA.R_oeis_a387940_R2.existence_iff_primeGap_or_nextSquare n
      (Finset.mem_Icc.mp hn).1).mp hw
    exact h.elim hs hp

/-- Doubling an input with no witness gives an exceptional even difference. -/
theorem exceptional_count_le_primeDifferenceExceptions (N : ℕ) :
    (witnessExceptions N).card ≤ (primeDifferenceExceptions (2*N)).card := by
  classical
  have hi : Function.Injective (fun n : ℕ => 2*n) := by
    intro a b hab
    change 2*a = 2*b at hab
    omega
  calc
    (witnessExceptions N).card =
        ((witnessExceptions N).image (fun n => 2*n)).card :=
      (Finset.card_image_of_injective _ hi).symm
    _ ≤ (primeDifferenceExceptions (2*N)).card := by
      apply Finset.card_le_card
      intro d hd
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
      have hn' : n ∈ Finset.Icc 1 N ∧ ¬ hasWitness n := by
        simpa only [witnessExceptions, Finset.mem_filter] using hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn'.1).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn'.1).2
      simp only [primeDifferenceExceptions, Finset.mem_filter]
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨⟨n, by omega⟩, ?_⟩⟩
      rintro ⟨p, hp, hq⟩
      exact hn'.2 (OMA.R_oeis_a387940_R2.fromPrimeGap n p (by omega) hp hq)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387940.main := by
  classical
  intro h1 h2 n hn
  by_cases h : n ≤ 300
  · exact h1 n h hn
  by_cases hs : Squarefree (2*n + 1) ∧ (2*n + 1).IsSemiprime
  · exact OMA.R_oeis_a387940_R2.fromNextSquare n hs.1 hs.2
  · obtain ⟨p, hp, hq⟩ := h2 n (by omega) hs
    exact OMA.R_oeis_a387940_R2.fromPrimeGap n p (by omega) hp hq

end OMA.R_oeis_a387940_R3
