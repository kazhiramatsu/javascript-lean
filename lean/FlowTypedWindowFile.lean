import FlowTypedWindowObserve
import FlowTypedWindowSheet

/-! The source parser and both script modes feed the same per-row
conversion, construction and byte-access plans. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowComposition
open TypedWindow
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Method Request Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
variable {e : Element} {f : Factory} {w : Witness} {q : Request} {m : Method}
  {a : Input} {env : Setup} {cut : Span} {h t : Memory} {le : Bool} {mem : Bytes}
variable {p : TypedWindow.Program}

def Checked (p : TypedWindow.Program) :=
  Sheet p.input p.rows (fun e _ => select e) (Completed p.input p.bindings)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,sheet_iff (goal:=Successful p.input p.bindings) (fun _ _ _ _ _ => completed_iff)]
  exact ⟨fun ⟨live,run⟩ => ⟨live,run⟩,fun hit => ⟨hit.nonempty,hit.run⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedWindow.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedWindow.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedWindowComposition
