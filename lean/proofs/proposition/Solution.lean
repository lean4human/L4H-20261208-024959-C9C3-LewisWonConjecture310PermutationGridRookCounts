-- trureturing-ref: e06a13acafb2078b0f9de23b9d7aeb845b287ea0
import Target
import D5.S3.Combinatorics.CrosswordPermutationGridRefutation

open D5.S3.Combinatorics

private theorem lewisWon_zero_grid_count (w : Equiv.Perm (Fin 0)) :
    CrosswordRookCounts.rookCount (CrosswordPermutationGridRefutation.permGrid w) = 1 := by
  have hempty : CrosswordPermutationGridRefutation.permGrid w = ∅ := by
    ext c
    exact Fin.elim0 c.1
  simp [hempty, CrosswordRookCounts.rookCount, CrosswordRookCounts.IsRookPlacement,
    Finset.filter_singleton]

private theorem lewisWon_one_grid_count :
    lewisWonRookCount (lewisWonWhiteCells (Equiv.refl (Fin 1))) = 1 := by
  have hempty : lewisWonWhiteCells (Equiv.refl (Fin 1)) = ∅ := by
    ext c
    simp only [Finset.notMem_empty, iff_false]
    intro hwhite
    exact (Finset.mem_filter.mp hwhite).2 (Subsingleton.elim _ _)
  simp [hempty, lewisWonRookCount, lewisWonCompletePlacement, Finset.filter_singleton]

private theorem lewisWon_target_iff_upstream :
    wishpool_target_prop ↔ CrosswordPermutationGridRefutation.claim := by
  have hattain (r : ℕ) :
      (∃ n : ℕ, 0 < n ∧ ∃ w : Equiv.Perm (Fin n), lewisWonRookCount (lewisWonWhiteCells w) = r) ↔
      (∃ n : ℕ, ∃ w : Equiv.Perm (Fin n),
        CrosswordRookCounts.rookCount (CrosswordPermutationGridRefutation.permGrid w) = r) := by
    constructor
    · rintro ⟨n, _, w, hw⟩
      exact ⟨n, w, hw⟩
    · rintro ⟨n, w, hw⟩
      cases n with
      | zero =>
          have hr : r = 1 := hw.symm.trans (lewisWon_zero_grid_count w)
          exact ⟨1, by decide, Equiv.refl (Fin 1), lewisWon_one_grid_count.trans hr.symm⟩
      | succ n => exact ⟨n + 1, Nat.succ_pos n, w, hw⟩
  constructor
  · intro h r hr
    exact (hattain r).symm.trans (h r hr)
  · intro h r hr
    exact (hattain r).trans (h r hr)

theorem wishpool_disproof : ¬ wishpool_target_prop := fun h =>
  CrosswordPermutationGridRefutation.result (lewisWon_target_iff_upstream.mp h)
