import formal.Cover

/- Independent public statement with a strict cube count. This file uses no
recursive expectation, ordering, normalization algorithm or certificates in
the definition of the function whose supremum is sought. -/
namespace Specification
noncomputable section

def tailSup (t : ℝ) : ℝ :=
  sSup {p : ℝ | ∃ (n : ℕ) (a : Fin n → ℝ), (∑ i, a i ^ 2) = 1 ∧
    ((Finset.univ.filter (fun ε : Fin n → Bool =>
      t < ∑ i, if ε i then a i else -a i)).card : ℝ) / 2^n = p}

def target : Prop :=
  tailSup (Real.sqrt 2) = 1/8 ∧ tailSup (Real.sqrt 3) = 1/16 ∧ tailSup 2 = 9/256

theorem statement_check : target = HP.Conjecture61 := rfl

theorem lower : 1/8 ≤ tailSup (Real.sqrt 2) ∧ 1/16 ≤ tailSup (Real.sqrt 3) ∧
    9/256 ≤ tailSup 2 :=
  ⟨HP.lower2 _ le_rfl (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)),
   HP.lower3 _ le_rfl ((Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)),
   HP.lower4⟩

theorem exact_reduction :
    target ↔ HP.Test 2 1 8 ∧ HP.Test 3 1 16 ∧ HP.Test 4 9 256 :=
  HP.arithmetic_equivalence

theorem counterexample_iff :
    ¬ target ↔ (∃ a : List ℕ, a.Pairwise (· ≥ ·) ∧ 3 < a.length ∧
        2^a.length < 8 * HP.hits 2 (HP.normSq a) (HP.cutoff 2 a) a 0) ∨
      (∃ a : List ℕ, a.Pairwise (· ≥ ·) ∧ 4 < a.length ∧
        2^a.length < 16 * HP.hits 3 (HP.normSq a) (HP.cutoff 3 a) a 0) ∨
      (∃ a : List ℕ, a.Pairwise (· ≥ ·) ∧ 5 < a.length ∧
        9*2^a.length < 256 * HP.hits 4 (HP.normSq a) (HP.cutoff 4 a) a 0) := by
  rw [exact_reduction,not_and_or,not_and_or]
  simp only [HP.Test,HP.Pass,one_mul]
  push_neg
  rfl
end
end Specification
