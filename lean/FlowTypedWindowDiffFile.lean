import FlowTypedWindowDiffCoerce

/-! The string comparison uses the very same view, length and
post-call storage already checked against the indexed result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowDiffComposition
open TypedWindowDiff
open TypedWindow (Row output post rebase Event Memory)
open TypedSpecies (Input original resultId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Values (Text)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
variable {a : Snapshot} {r : Row} {h t : Memory} {e : Element} {f : Factory}
  {s : Text} {out : Objects.Completion V} {le : Bool} {mem : Bytes}
open TypedWindowComposition (Sheet sheet_iff select Phases phases_iff)
open TypedWindowSizesComposition (Size size_iff)
variable {p : TypedWindowDiff.Program}

def Compared (p : TypedWindowDiff.Program) (e : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (r : Row) :=
  let w := original p.input e f
  ∃ cut t, Phases p.input .absent e f le mem r cut t ∧
    Size (output w cut r.request.method) r.expected.length ∧
    Convey ⟨output w cut r.request.method,le,post w cut (rebase mem) r.request.method⟩

theorem row_iff :
    (Trace (select e r) () () () ∧ Compared p e f le mem r) ↔ RowDone p e f le mem r := by
  constructor
  · rintro ⟨get,cut,t,run,size,s⟩
    exact ⟨cut,t,phases_iff.mp ⟨get,run⟩,size_iff.mp size,conveyed_iff.mp s⟩
  · rintro ⟨cut,t,ok,size,s⟩
    obtain ⟨get,run⟩ := phases_iff.mpr ok
    exact ⟨get,cut,t,run,size_iff.mpr size,conveyed_iff.mpr s⟩

def Checked (p : TypedWindowDiff.Program) :=
  Sheet p.input p.rows (fun e _ => select e) (Compared p)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,sheet_iff (goal:=RowDone p) (fun _ _ _ _ _ => row_iff)]
  exact ⟨fun ⟨live,run⟩ => ⟨live,run⟩,fun hit => ⟨hit.nonempty,hit.run⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedWindowDiff.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedWindowDiff.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedWindowDiffComposition
