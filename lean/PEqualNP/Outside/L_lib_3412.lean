import PEqualNP.Defs
import PEqualNP.Defs.Search

namespace PEqualNP.Outside.L_lib_3412

lemma sat_filter_of_sat_all (m : ℕ) (scope : Fin m → Fin 3 → ℕ) (S : Finset (Fin m))
    (sgn τ : Fin m → Fin 3 → Bool) (hτ : ∀ c ∈ S, τ c = sgn c)
    (h : PEqualNP.Search.Satisfiable
      ((List.finRange m).map (fun c => (List.finRange 3).map (fun p => (scope c p, τ c p))))) :
    PEqualNP.Search.Satisfiable
      (((List.finRange m).filter (fun c => decide (c ∈ S))).map
        (fun c => (List.finRange 3).map (fun p => (scope c p, sgn c p)))) := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  simp only [PEqualNP.Search.CNF.eval, List.all_eq_true, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq] at hσ ⊢
  rintro cl ⟨c, hcS, rfl⟩
  have hc := hσ ((List.finRange 3).map (fun p => (scope c p, τ c p))) ⟨c, rfl⟩
  simpa [hτ c hcS] using hc

lemma sat_extend (m : ℕ) (scope : Fin m → Fin 3 → ℕ) (S : Finset (Fin m))
    (sgn : Fin m → Fin 3 → Bool)
    (h : PEqualNP.Search.Satisfiable
      (((List.finRange m).filter (fun c => decide (c ∈ S))).map
        (fun c => (List.finRange 3).map (fun p => (scope c p, sgn c p))))) :
    ∃ τ : Fin m → Fin 3 → Bool, (∀ c ∈ S, τ c = sgn c) ∧
      PEqualNP.Search.Satisfiable
        ((List.finRange m).map (fun c => (List.finRange 3).map (fun p => (scope c p, τ c p)))) := by
  classical
  rcases h with ⟨σ, hσ⟩
  let τ : Fin m → Fin 3 → Bool := fun c p => if c ∈ S then sgn c p else σ (scope c p)
  refine ⟨τ, ?_, ⟨σ, ?_⟩⟩
  · intro c hc
    funext p
    simp [τ, hc]
  · simp only [PEqualNP.Search.CNF.eval, List.all_eq_true, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq] at hσ ⊢
    rintro cl ⟨c, rfl⟩
    by_cases hc : c ∈ S
    · have h1 := hσ ((List.finRange 3).map (fun p => (scope c p, sgn c p))) ⟨c, hc, rfl⟩
      simpa [τ, hc] using h1
    · simp only [PEqualNP.Search.Clause.eval, List.any_eq_true, List.mem_map,
        List.mem_finRange, true_and]
      refine ⟨(scope c 0, σ (scope c 0)), ⟨0, by simp [τ, hc]⟩, ?_⟩
      simp [PEqualNP.Search.Literal.eval]

end PEqualNP.Outside.L_lib_3412

theorem PEqualNP.Outside.L_lib_3412 :
    ∀ (m : ℕ) (scope : Fin m → Fin 3 → ℕ) (S : Finset (Fin m)) (sgn : Fin m → Fin 3 → Bool),
      (∀ τ : Fin m → Fin 3 → Bool, (∀ c ∈ S, τ c = sgn c) →
          ¬ PEqualNP.Search.Satisfiable
            ((List.finRange m).map (fun c => (List.finRange 3).map (fun p => (scope c p, τ c p))))) ↔
        ¬ PEqualNP.Search.Satisfiable
          (((List.finRange m).filter (fun c => decide (c ∈ S))).map
            (fun c => (List.finRange 3).map (fun p => (scope c p, sgn c p)))) := by
  intro m scope S sgn
  constructor
  · intro hAll hSat
    obtain ⟨τ, hτ, hSatAll⟩ := PEqualNP.Outside.L_lib_3412.sat_extend m scope S sgn hSat
    exact hAll τ hτ hSatAll
  · intro hUnsat τ hτ hSatAll
    exact hUnsat (PEqualNP.Outside.L_lib_3412.sat_filter_of_sat_all m scope S sgn τ hτ hSatAll)
