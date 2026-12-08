import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Fin.Basic

/-- A cell is a pair of row and column indices. -/
abbrev LewisWonCell (n : ℕ) := Fin n × Fin n

/-- The white cells of the permutation grid. The black cell of row i is (i, w i). -/
def lewisWonWhiteCells {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (LewisWonCell n) :=
  Finset.univ.filter (fun c => w c.1 ≠ c.2)

/-- Two cells share an across word exactly when they are in the same row
and the horizontal interval between them consists entirely of white cells. -/
def lewisWonSameAcross {n : ℕ} (W : Finset (LewisWonCell n)) (c d : LewisWonCell n) : Prop :=
  c.1 = d.1 ∧ ∀ j : Fin n, min c.2 d.2 ≤ j → j ≤ max c.2 d.2 → (c.1, j) ∈ W

/-- The analogous vertical condition for a down word. -/
def lewisWonSameDown {n : ℕ} (W : Finset (LewisWonCell n)) (c d : LewisWonCell n) : Prop :=
  c.2 = d.2 ∧ ∀ i : Fin n, min c.1 d.1 ≤ i → i ≤ max c.1 d.1 → (i, c.2) ∈ W

/-- A complete non-attacking placement uses white cells and meets each word exactly once.
The pairwise condition gives uniqueness, and coverage of each white cell gives existence. -/
def lewisWonCompletePlacement {n : ℕ}
    (W R : Finset (LewisWonCell n)) : Prop :=
  R ⊆ W ∧
    (∀ c ∈ R, ∀ d ∈ R, c ≠ d → ¬ lewisWonSameAcross W c d ∧ ¬ lewisWonSameDown W c d) ∧
    ∀ c ∈ W, (∃ d ∈ R, lewisWonSameAcross W c d) ∧ (∃ d ∈ R, lewisWonSameDown W c d)

open Classical in
noncomputable def lewisWonRookCount {n : ℕ} (W : Finset (LewisWonCell n)) : ℕ :=
  (W.powerset.filter (fun R => lewisWonCompletePlacement W R)).card

/-- Lewis and Won, Conjecture 3.10. -/
def wishpool_target_prop : Prop :=
  ∀ r : ℕ, 0 < r →
    ( (∃ n : ℕ, 0 < n ∧ ∃ w : Equiv.Perm (Fin n), lewisWonRookCount (lewisWonWhiteCells w) = r)
      ↔ (r ≠ 4 ∧ r ≠ 12 ∧ r % 4 ≠ 3) )
