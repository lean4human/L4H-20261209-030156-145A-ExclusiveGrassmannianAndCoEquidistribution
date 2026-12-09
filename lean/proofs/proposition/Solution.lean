import Target
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open AceskaKaczanowski43
open scoped BigOperators

private theorem coherence_le_iff {n k : ℕ} (F G : Fin n → Fin k → ℝ) (b : NNReal) :
    coherence F G ≤ b ↔ ∀ i j, i ≠ j → crossMagnitude F G i j ≤ b := by
  unfold coherence
  rw [Finset.sup_le_iff]
  constructor
  · intro h i j hij
    exact h (i, j) (by simp [hij])
  · rintro h ⟨i, j⟩ hij
    exact h i j (by simpa using hij)

private theorem magnitude_le_coherence {n k : ℕ} (F G : Fin n → Fin k → ℝ)
    (i j : Fin k) (h : i ≠ j) : crossMagnitude F G i j ≤ coherence F G :=
  (coherence_le_iff F G _).mp le_rfl i j h

private theorem not_exclusivity_implies_coEquidistribution :
    ¬ (∀ n k (F G : Fin n → Fin k → ℝ), n ≤ k → IsDual F G →
      Exclusive F G → CoEquidistributed F G) := by
  intro claim
  let F : Fin 1 → Fin 2 → ℝ := fun _ => ![2, 1]
  let G : Fin 1 → Fin 2 → ℝ := fun _ => ![2 / 5, 1 / 5]
  have dual : IsDual F G := by
    intro a b
    fin_cases a
    fin_cases b
    norm_num [F, G, Fin.sum_univ_two]
  have upper : coherence F G ≤ 2 / 5 := by
    apply (coherence_le_iff F G _).mpr
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals
      apply NNReal.coe_le_coe.mp
      norm_num [crossMagnitude, F, G, coe_nnnorm, Real.norm_eq_abs]
  have bounds (H : Fin 1 → Fin 2 → ℝ) :
      H 0 0 ≤ (coherence F H : ℝ) ∧ 2 * H 0 1 ≤ (coherence F H : ℝ) := by
    have first := NNReal.coe_le_coe.mpr (magnitude_le_coherence F H 1 0 (by decide))
    have second := NNReal.coe_le_coe.mpr (magnitude_le_coherence F H 0 1 (by decide))
    norm_num [crossMagnitude, F, coe_nnnorm, Real.norm_eq_abs] at first second
    exact ⟨(le_abs_self _).trans first, (le_abs_self _).trans (by simpa [mul_comm] using second)⟩
  have reconstruction (H : Fin 1 → Fin 2 → ℝ) (hH : IsDual F H) :
      2 * H 0 0 + H 0 1 = 1 := by
    simpa [F, Fin.sum_univ_two] using hH 0 0
  have lower (H : Fin 1 → Fin 2 → ℝ) (hH : IsDual F H) : 2 / 5 ≤ coherence F H := by
    obtain ⟨first, second⟩ := bounds H
    have identity := reconstruction H hH
    apply NNReal.coe_le_coe.mp
    norm_num
    linarith
  have exclusive : Exclusive F G := by
    refine ⟨fun H hH => upper.trans (lower H hH), ?_⟩
    intro H hH hle
    obtain ⟨first, second⟩ := bounds H
    have identity := reconstruction H hH
    have bound := NNReal.coe_le_coe.mpr (hle.trans upper)
    norm_num at bound
    funext a i
    fin_cases a
    fin_cases i <;> norm_num [G] <;> linarith
  obtain ⟨π, hπ⟩ := claim 1 2 F G (by decide) dual exclusive 0 1
  have eq := congrArg (fun x : NNReal => (x : ℝ)) (hπ 0)
  generalize π 0 = i at eq
  fin_cases i <;> norm_num [crossMagnitude, F, G, coe_nnnorm, Real.norm_eq_abs] at eq

private theorem not_coEquidistribution_implies_exclusivity :
    ¬ (∀ n k (F G : Fin n → Fin k → ℝ), n ≤ k → IsDual F G →
      CoEquidistributed F G → Exclusive F G) := by
  intro claim
  let F : Fin 2 → Fin 4 → ℝ := ![![1, 1, 0, 0], ![0, 0, 1, 1]]
  let G : Fin 2 → Fin 4 → ℝ := ![![1 / 2, 1 / 2, 0, 0], ![0, 0, 1 / 2, 1 / 2]]
  let H : Fin 2 → Fin 4 → ℝ := ![![1 / 2, 1 / 2, 0, 0], ![1 / 4, -1 / 4, 1 / 2, 1 / 2]]
  have dualG : IsDual F G := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [F, G, Fin.sum_univ_succ]
  have dualH : IsDual F H := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [F, H, Fin.sum_univ_succ]
  have co : CoEquidistributed F G := by
    let swapBlocks : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
    intro j l
    fin_cases j <;> fin_cases l
    all_goals
      first
      | refine ⟨Equiv.refl _, ?_⟩
        intro i
        fin_cases i <;> norm_num [crossMagnitude, F, G, Fin.sum_univ_two]
        done
      | refine ⟨swapBlocks, ?_⟩
        intro i
        fin_cases i <;>
          norm_num [swapBlocks, Equiv.swap_apply_def, crossMagnitude, F, G, Fin.sum_univ_two]
  have upper : coherence F G ≤ 1 / 2 ∧ coherence F H ≤ 1 / 2 := by
    constructor
    all_goals
      apply (coherence_le_iff F _ _).mpr
      intro i j _
      apply NNReal.coe_le_coe.mp
      fin_cases i <;> fin_cases j <;>
        norm_num [crossMagnitude, F, G, H, coe_nnnorm, Real.norm_eq_abs, Fin.sum_univ_two]
  have lower (K : Fin 2 → Fin 4 → ℝ) (hK : IsDual F K) : 1 / 2 ≤ coherence F K := by
    have first := NNReal.coe_le_coe.mpr (magnitude_le_coherence F K 1 0 (by decide))
    have second := NNReal.coe_le_coe.mpr (magnitude_le_coherence F K 0 1 (by decide))
    norm_num [crossMagnitude, F, coe_nnnorm, Real.norm_eq_abs, Fin.sum_univ_two] at first second
    have identity := hK 0 0
    norm_num [F, Fin.sum_univ_succ] at identity
    have firstSigned := le_abs_self (K 0 0)
    have secondSigned := le_abs_self (K 0 1)
    apply NNReal.coe_le_coe.mp
    norm_num
    linarith
  have minG := le_antisymm upper.1 (lower G dualG)
  have minH := le_antisymm upper.2 (lower H dualH)
  have eq := (claim 2 4 F G (by decide) dualG co).2 H dualH (minH.trans minG.symm).le
  have entry := congrFun (congrFun eq 1) 0
  norm_num [H, G] at entry

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact not_exclusivity_implies_coEquidistribution (fun n k F G hn hdual => (h.1 n k F G hn hdual).mp)
