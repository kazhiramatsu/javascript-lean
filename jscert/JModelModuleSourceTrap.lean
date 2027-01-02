import JModelModuleSourceLoad

/-!
A gate with only a self import exports no binding, even for the name
default. Host refusal preempts that missing export. The two distinct
host answers can be supplied exactly when their request keys differ.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceTrap
open Test262 Test262.ModuleSourceRefusal
open SourceLoad (Request)
variable {gate : String} {k : ModuleSourceRefusal.Kind}

theorem missing (t : Trap) : Modules.Resolves t.table t.goal .absent := by
  let q : Modules.Query := ⟨t.path,t.missing⟩
  have shape : Modules.select t.table t.goal =
      some (if t.missing == "default" then .answer .absent
        else .follow (.stars [q] t.missing [])) := by
    rw [Trap.goal,Modules.select]
    dsimp only
    rw [Trap.table,Modules.fetch,Modules.findSource,ite_eq_left rfl]
    rfl
  cases h : t.missing == "default" with
  | true =>
    rw [h] at shape
    exact .answer shape
  | false =>
    rw [h] at shape
    exact .follow shape (.answer rfl)

def refuse (k : ModuleSourceRefusal.Kind) (id : Nat) : Host :=
  fun phase path => if (phase,path) = (k.phase,denied) then some id else none

theorem feasible (id : Nat) : (∃ host : Host,
    host .evaluation gate = none ∧ host k.phase denied = some id) ↔
    (DynamicSource.Phase.evaluation,gate) ≠ (k.phase,denied) := by
  constructor
  · rintro ⟨host,one,two⟩ eq
    have same := congrArg (fun p : Request => host p.1 p.2) eq
    have bad := one.symm.trans (same.trans two)
    cases bad
  · intro diff
    exact ⟨refuse k id,ite_eq_right diff,ite_eq_left rfl⟩

theorem always (gate : String) (id : Nat) :
    (∃ host : Host, host .evaluation gate = none ∧
      host ModuleSourceRefusal.Kind.phased.phase denied = some id) ∧
    (∃ host : Host, host .evaluation gate = none ∧
      host ModuleSourceRefusal.Kind.multiline.phase denied = some id) :=
  ⟨(feasible _).mpr (fun eq => by cases eq),(feasible _).mpr (fun eq => by cases eq)⟩

theorem ordinary (gate : String) (id : Nat) : (∃ host : Host,
    host .evaluation gate = none ∧ host ModuleSourceRefusal.Kind.ordinary.phase denied = some id) ↔
    gate ≠ denied := by
  rw [feasible]
  exact ⟨fun ne eq => ne (by cases eq; rfl),fun ne eq => ne (Prod.mk.inj eq).2⟩

end JsProof.JSCert.Registered.SourceTrap
