import OMAStatements.S_mo_482599
/- References:
Taras Banakh, Is every finite plane with a characteristic Desarguesian?, 2024,
https://mathoverflow.net/questions/482599
-/

-- Problem: Is every finite plane with a characteristic Desarguesian?
-- Upstream: formal-conjectures statements/mo-482599.lean:0 (declaration OMA.S_mo_482599.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_482599

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482599.main) := by
  intro h
  have hPlane : IsProjPlane (Set.univ : Set Empty) ∅ := by
    simp [IsProjPlane]
  have hChar : HasCharacteristic (Set.univ : Set Empty) ∅ 2 := by
    intro Q hQ
    have hEmpty : Q = ∅ := by
      ext x
      exact x.elim
    have hCard := hQ.2.1
    norm_num [hEmpty] at hCard
  obtain ⟨D, inst, φ, _⟩ := h Empty ∅ hPlane 2 Nat.prime_two hChar
  let _ : DivisionRing D := inst
  have hv : (fun _ : Fin 3 => (1 : D)) ≠ 0 := by
    intro hzero
    exact one_ne_zero (congrFun hzero 0)
  exact (φ.symm (Projectivization.mk D _ hv)).elim
