import FlowTypedJoinGrowthResize
import Test262TypedJoinOnce

/-! The single Int8Array example executes the same linked conversion
and resize path as the constructor helper. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedJoinOnceComposition
open TypedJoinOnce
open TypedJoinGrowthComposition (Conditions run_iff)
open DataViewFlow (Trace)
variable {p : TypedJoinOnce.Program}

def Checked (p : TypedJoinOnce.Program) :=
  ∀ le, Trace (TypedRangeComposition.member "join" TypedJoin.method .int8) () () () ∧
    Conditions p .int8 le

theorem checked_iff : Checked p ↔ Passed p := forall_congr' fun _ => run_iff

theorem one_call (ok : Checked p) :
    Trace (TypedJoinDetachComposition.primitive p.separator) TypedJoinDetach.initial
      (.normal (.primitive (.text p.separator))) TypedJoinDetach.changed ∧
    TypedJoinDetach.changed.extra = 1 :=
  let hit := run_iff.mp (ok false)
  ⟨TypedJoinDetachComposition.primitive_iff.mpr hit.converted,hit.finish⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedJoinOnce.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedJoinOnce.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedJoinOnceComposition
