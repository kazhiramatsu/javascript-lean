import FlowTypedCallbackChangeResult
import Test262TypedCallbackChange

/-! The same mutable callback program covers both directions, adjacent
edits and reflective writes. All selected factory visits remain ordered. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackChangeComposition
open TypedCallbackChange
open TypedArrayWrite (Layout fromView fromHeap)
open TypedArrayUpdate (Image image)
open Objects.Assign (indexKey)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect store sequence lookup_eq continue_eq expansion)
open Flow.VM (start)
open Objects.ArrayCallback (Trail Event)
open TypedArrayStates (callbackId)
variable {q : Task} {out : Trail Journal} {call : Objects.ArrayCallback.Invocation}
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
variable {k : Element} {f : Factory} {le : Bool}

theorem factories_iff {P Q : Factory → Element → Prop} {ks : List Element} {fs : List Factory}
    (each : ∀ f k, P f k ↔ Q f k) : Factories P ks fs ↔ Factories Q ks fs := by
  constructor
  · intro ran
    induction ran with
    | nil => exact .nil
    | next hit _ ih =>
      exact .next (TypedArrayFamily.visits_iff.mpr fun k mem =>
        (each _ k).mp (TypedArrayFamily.visits_iff.mp hit k mem)) ih
  · intro ran
    induction ran with
    | nil => exact .nil
    | next hit _ ih =>
      exact .next (TypedArrayFamily.visits_iff.mpr fun k mem =>
        (each _ k).mpr (TypedArrayFamily.visits_iff.mp hit k mem)) ih

def Ran (q : Task) := ∀ flags half le,
  Factories (fun f k => Visit q k (selected q f) le)
    (q.family.elements half) (TypedArraySetup.factories .mutable flags)

theorem ran_iff : Ran q ↔ TypedCallbackChange.Ran q :=
  ⟨fun all flags half le => (factories_iff fun _ _ => visit_iff).mp (all flags half le),
    fun all flags half le => (factories_iff fun _ _ => visit_iff).mpr (all flags half le)⟩

def Passed (p : TypedCallbackChange.Program) := Ran p.task

theorem passed_iff {p : TypedCallbackChange.Program} :
    Passed p ↔ TypedCallbackChange.Passed p := ran_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCallbackChange.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedCallbackChange.Tokens}
    {p : TypedCallbackChange.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedCallbackChange.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedCallbackChangeComposition
