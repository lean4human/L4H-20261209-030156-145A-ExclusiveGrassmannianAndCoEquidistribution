import Mathlib.Analysis.Complex.Basic

open scoped BigOperators

/-- The coordinate form of dual reconstruction, `F G* = I`.
Taking the adjoint gives `G F* = I`. Both families therefore span. -/
def AceskaKaczanowski43.IsDual {𝕜 : Type} [RCLike 𝕜] {n k : ℕ}
    (F G : Fin n → Fin k → 𝕜) : Prop :=
  ∀ a b, (∑ i, F a i * star (G b i)) = if a = b then 1 else 0

/-- The magnitude of entry `(i,j)` in the cross-Gramian. -/
noncomputable def AceskaKaczanowski43.crossMagnitude {𝕜 : Type} [RCLike 𝕜] {n k : ℕ}
    (F G : Fin n → Fin k → 𝕜) (i j : Fin k) : NNReal :=
  ‖∑ a, F a i * star (G a j)‖₊

/-- The maximum over off-diagonal entries, taken as zero if there are none. -/
noncomputable def AceskaKaczanowski43.coherence {𝕜 : Type} [RCLike 𝕜] {n k : ℕ}
    (F G : Fin n → Fin k → 𝕜) : NNReal :=
  ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2)).sup
    (fun p => AceskaKaczanowski43.crossMagnitude F G p.1 p.2)

/-- Among all duals of `F`, the given dual `G` uniquely minimizes coherence.
The duality of `G` is supplied in the target. -/
def AceskaKaczanowski43.Exclusive {𝕜 : Type} [RCLike 𝕜] {n k : ℕ}
    (F G : Fin n → Fin k → 𝕜) : Prop :=
  (∀ H, AceskaKaczanowski43.IsDual F H →
    AceskaKaczanowski43.coherence F G ≤ AceskaKaczanowski43.coherence F H) ∧
  (∀ H, AceskaKaczanowski43.IsDual F H →
    AceskaKaczanowski43.coherence F H ≤ AceskaKaczanowski43.coherence F G → H = G)

/-- Every pair of whole columns has the same magnitudes up to a permutation. -/
def AceskaKaczanowski43.CoEquidistributed {𝕜 : Type} [RCLike 𝕜] {n k : ℕ}
    (F G : Fin n → Fin k → 𝕜) : Prop :=
  ∀ j l, ∃ π : Equiv.Perm (Fin k), ∀ i,
    AceskaKaczanowski43.crossMagnitude F G i j =
      AceskaKaczanowski43.crossMagnitude F G (π i) l

def AceskaKaczanowski43.Claim (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ n k (F G : Fin n → Fin k → 𝕜), n ≤ k → AceskaKaczanowski43.IsDual F G →
    (AceskaKaczanowski43.Exclusive F G ↔ AceskaKaczanowski43.CoEquidistributed F G)

/-- The equivalence in Aceska and Kaczanowski, Conjecture 43, arXiv:2205.05613v3. -/
def wishpool_target_prop : Prop :=
  AceskaKaczanowski43.Claim ℝ ∧ AceskaKaczanowski43.Claim ℂ
