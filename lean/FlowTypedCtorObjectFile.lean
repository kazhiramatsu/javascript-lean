import FlowTypedCtorObjectStorage
import FlowTypedCtorObjectResult

/-! Each helper callback constructs its instance using the selected
element type. Its final state is the common source observation while
the physical bytes and normalization are specific to its element type. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObjectComposition
open TypedCtorObject
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticGate.Id (typed)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect fetch sequence isolate isolate_iff)
open Flow (Runs)
open GeneratorMeta (V)
variable {p : TypedCtorObject.Program} {s : Source} {e : Element}
  {z : End TypedCtorObject.State} {a : Place} {h t : Memory} {i target : Nat} {v : V}
open TypedArrayFamily (Visits visits_iff)

def Checked (p : TypedCtorObject.Program) :=
  Setup p.source ∧ ∃ z a, Result p z a ∧ ∀ flags : Features,
    flags.direct = [Factory.passthrough] ∧
      ∀ half, Visits (Executed p z a) (p.source.family.elements half)

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · rintro ⟨_,z,a,ok,all⟩
    refine ⟨z,a,result_iff.mp ok,fun flags => ⟨(all flags).1,fun half => visits_iff.mpr ?_⟩⟩
    exact fun e m => executed_iff.mp (visits_iff.mp ((all flags).2 half) e m)
  · rintro ⟨z,a,ok,all⟩
    refine ⟨setup p.source,z,a,result_iff.mpr ok,
      fun flags => ⟨(all flags).1,fun half => visits_iff.mpr ?_⟩⟩
    exact fun e m => executed_iff.mpr (visits_iff.mp ((all flags).2 half) e m)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCtorObject.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedCtorObject.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedCtorObjectComposition
