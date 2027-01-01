import FlowTypedCtorBufferScript
import Test262TypedCtorDetach

/-!
The same source and parser select both profiles. The template fixes
whether the detach helper is present. A successful window must finish
with the corresponding exact count in every callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorBufferComposition
open Objects TypedArrays Flow.Linear TypedCtorBuffer
open TypedArrayFamily (Features Factory Visits address)
open TypedArrayStates (bufferId targetId)
open TypedArrays.Region (Fault Constructed)
open TypedRegionComposition (Answer)
open DataViewFlow (Trace)
variable {host : Bool} {s t u : State} {e : Element} {b : Backing} {c : Call}
  {q : Claim} {out : Answer} {x : Check} {xs ys : List Check} {p : TypedCtorBuffer.Program}
  {strict : Bool}


def PassWith (host strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File host p

def Pass := PassWith false

theorem passWith_iff {effective : String} :
    PassWith host strict effective ↔ TypedCtorBuffer.PassWith host strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TypedCtorBuffer.Pass strict effective := passWith_iff

theorem detach_iff {effective : String} :
    PassWith true strict effective ↔ TypedCtorDetach.Pass strict effective := passWith_iff

theorem both {withDetach : Bool} {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : check withDetach p = true) (mode : Bool) :
    PassWith withDetach mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,check_iff.mp checked⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  both bind comment lex read checked mode

theorem detachBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : TypedCtorDetach.verify p = true) (mode : Bool) :
    PassWith true mode (script mode src) :=
  both bind comment lex read checked mode

end JsProof.Test262.TypedCtorBufferComposition
