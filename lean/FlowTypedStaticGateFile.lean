import FlowTypedStaticGateCalls

/-! The direct factory loop records every concrete element kind. The
same bound list works for all callbacks, since the gate machine has
no element-dependent transition before its failure. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticGateComposition
open TypedStaticGate
open Objects.TypedArrays.Static (Phase End)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {h t : Memory} {p : TypedStaticGate.Program} {c : Call} {n : Nat}
open TypedArrayVisits (visit visit_iff)

def Helpers (p : TypedStaticGate.Program) (ks : List Nat) : Prop :=
  match p.family with
  | none => Trace (trial p ks) () () ()
  | some family => ∀ flags : Features, flags.direct = [Factory.passthrough] ∧
      ∀ half, Trace (visit (fun _ => trial p ks) (family.elements half))
        () (family.elements half) ()

def Checked (p : TypedStaticGate.Program) :=
  p.calls ≠ [] ∧ ∃ ks, Trace (trial p ks) () () () ∧ Helpers p ks

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · rintro ⟨used,ks,body,helpers⟩
    refine ⟨used,trial_iff.mp ⟨ks,body⟩,?_⟩
    unfold Expanded
    unfold Helpers at helpers
    cases eq : p.family with
    | none => exact trial_iff.mp ⟨ks,body⟩
    | some f =>
      rw [eq] at helpers
      exact fun flags => ⟨(helpers flags).1,fun half =>
        TypedArrayFamily.visits_iff.mpr fun e mem => trial_iff.mp
          ⟨ks,(visit_iff.mp ((helpers flags).2 half)).2 e mem⟩⟩
  · rintro ⟨used,run,helpers⟩
    obtain ⟨ks,body⟩ := trial_iff.mpr run
    refine ⟨used,ks,body,?_⟩
    unfold Helpers
    unfold Expanded at helpers
    cases eq : p.family with
    | none => exact body
    | some f =>
      rw [eq] at helpers
      exact fun flags => ⟨(helpers flags).1,fun _ => visit_iff.mpr ⟨rfl,fun _ _ => body⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedStaticGate.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedStaticGate.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedStaticGateComposition
