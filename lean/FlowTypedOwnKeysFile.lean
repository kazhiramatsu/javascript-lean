import FlowTypedOwnKeysRows
import FlowTypedRangeFile

/-! Shared prototype edits precede every receiver-local experiment. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnKeysComposition
open TypedOwnKeys
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Family)
open DataViewFlow (Trace)
open Flow.Linear (Code machine)
variable {w : Witness} {e : Element} {f : Factory} {s : Style}
  {family : Family} {le : Bool} {p : TypedOwnKeys.Program}
open TypedWindowComposition (Across across_iff)
open TypedRangeComposition (present present_iff)

def Checked (p : TypedOwnKeys.Program) :=
  Trace (present p.rows) () () () ∧
  Changes TypedArrayOrdinary.start (prefixWrites p.style) (initial p.style) ∧
  Across p.family (rows p) (Tests p)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,present_iff,changes_iff,across_iff
    (goal:=fun e f => ∀ le, TypedRange.Sequence (Observed p e f le) p.rows)
    (fun _ _ => rows_iff)]
  exact ⟨fun ⟨live,shared,exec⟩ => ⟨live,shared,exec⟩,fun ok => ⟨ok.nonempty,ok.shared,ok.run⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedOwnKeys.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedOwnKeys.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedOwnKeysComposition
