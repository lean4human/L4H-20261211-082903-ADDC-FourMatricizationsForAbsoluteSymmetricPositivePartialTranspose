import Mathlib

def wishpool_target_prop : Prop :=
  let slot : Matrix (Fin 4) (Fin 4) (Fin 10) :=
    !![0, 1, 2, 3;
       1, 4, 5, 6;
       2, 5, 7, 8;
       3, 6, 8, 9]
  let matricization (spectrum : Fin 10 → ℝ) (p : Fin 10 → Fin 10) :
      Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => if i = j then 2 * spectrum (p (slot i j)) else spectrum (p (slot i j))
  let psd (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
    ∀ x : Fin 4 → ℝ,
      0 ≤ Finset.univ.sum (fun i : Fin 4 =>
        Finset.univ.sum (fun j : Fin 4 => x i * A i j * x j))
  ∀ spectrum : Fin 10 → ℝ,
    Antitone spectrum →
    (0 ≤ spectrum 9) →
    (Finset.univ.sum (fun i : Fin 10 => spectrum i) = 1) →
    ((∀ p : Equiv.Perm (Fin 10), psd (matricization spectrum (fun i => p i))) ↔
      (psd (matricization spectrum ![9, 2, 1, 0, 3, 4, 5, 6, 7, 8]) ∧
       psd (matricization spectrum ![9, 2, 1, 0, 3, 4, 6, 5, 7, 8]) ∧
       psd (matricization spectrum ![9, 5, 1, 0, 4, 3, 2, 6, 7, 8]) ∧
       psd (matricization spectrum ![9, 6, 1, 0, 4, 3, 2, 5, 7, 8])))
