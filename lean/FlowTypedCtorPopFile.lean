import FlowTypedCtorPopInstall
import FlowTypedCtorObjectStorage

/-! The body writes the collected reverse-order items to a distinct
typed array. It empties the captured array, preserves the constructor
argument and keeps the replacement method on the shared prototype. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorPopComposition
open TypedCtorPop
open TypedCtorObject (Memory answer)
open TypedStaticGate.Id (src iter openIt)
open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (Code machine expansion effect sequence fetch)
open Flow (Runs)
open GeneratorMeta (V)
variable {h t : Memory} {v : V} {p : TypedCtorPop.Program}
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open TypedInput (request)
open TypedInputCells (Place)
open TypedArrayFamily (Visits Family Factory Features visits_iff)
open TypedStorage (Stored stored_iff)
open Objects.DataViews (Admits Update)
variable {e : Element} {z : End TypedCtorObject.State} {a : Place}

def port : Flow.TypedSequence.Port TypedCtorObject.State where
  length _ := .blocked "expected an iterator"
  construct _ _ := .blocked "already allocated"
  put := TypedCtorObjectComposition.put (.arrayLike 0 0)

theorem models : Flow.TypedSequence.Models port (shared ops) :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,TypedCtorObjectComposition.put_effect (.arrayLike 0 0)⟩

def Replayed (p : TypedCtorPop.Program) (z : End TypedCtorObject.State)
    (a : Place) (e : Element) :=
  TypedArrayWrite.isBig e = false ∧
  Flow.TypedSequence.Constructed port ops e request (initial p) z ∧
  (a.view e).length = some p.length ∧
  ∀ le, ∃ log, Stored (a.view e) le p.length z.heap.extra.raw (expected p) [] log ∧
    Admits Update.word log

theorem replayed_iff : Replayed p z a e ↔ Executed p z a e := by
  rw [Replayed,Flow.TypedSequence.construct_iff models]
  constructor
  · rintro ⟨number,ran,len,all⟩
    refine ⟨number,ran,fun _ alt => alt.unique ran,len,?_⟩
    intro le
    obtain ⟨log,bytes,admitLog⟩ := all le
    exact ⟨log,stored_iff.mp bytes,admitLog⟩
  · intro proof
    refine ⟨proof.numeric,proof.execution,proof.length,?_⟩
    intro le
    obtain ⟨log,bytes,admitLog⟩ := proof.physical le
    exact ⟨log,stored_iff.mpr bytes,admitLog⟩

def Checked (p : TypedCtorPop.Program) :=
  Installed p ∧ NextMatches ∧ ∃ (z : End TypedCtorObject.State) (a : Place),
    z.heap.extra.place = some a ∧ Completed p z a ∧ TypedCtorObject.Identity z.heap a.target ∧
    ∀ flags : Features, flags.direct = [Factory.passthrough] ∧
      ∀ half, Visits (Replayed p z a) (Family.numeric.elements half)

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · rintro ⟨changed,_,z,a,place,result,instanceProof,all⟩
    refine ⟨installed_iff.mp changed,z,a,place,result,instanceProof,fun flags =>
      ⟨(all flags).1,fun half => visits_iff.mpr ?_⟩⟩
    exact fun e m => replayed_iff.mp (visits_iff.mp ((all flags).2 half) e m)
  · rintro ⟨changed,z,a,place,result,instanceProof,all⟩
    refine ⟨installed_iff.mpr changed,next_matches,z,a,place,result,instanceProof,fun flags =>
      ⟨(all flags).1,fun half => visits_iff.mpr ?_⟩⟩
    exact fun e m => replayed_iff.mpr (visits_iff.mp ((all flags).2 half) e m)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCtorPop.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedCtorPop.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedCtorPopComposition
