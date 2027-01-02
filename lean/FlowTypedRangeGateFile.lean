import FlowTypedRangeGateHook
import FlowTypedSetTablesEntry

/-! Every mutable wrapper gets its own receiver and the exact
exceptional post-state. A second conversion or normal plan cannot
replace a failed one. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeGateComposition
open TypedRangeGate
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedRanges (Port Models Command prepare prepare_iff)
open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open TypedRangeComposition (step step_iff callable select Found found_iff Across across_iff)
open TypedSetGate (layout)
open TypedSetTables (view)
variable {p : TypedRangeGate.Program} {e : Element} {f : Factory} {n : Option Nat}
  {h t : Memory} {out : Objects.Completion Command}
open TypedSetTablesComposition (Created created_iff)
open TypedArraySetup (factories)

theorem method_iff {q : Request} {l : TypedArrayStates.Layout} {cap : Capacity} :
    (Trace (select q l.kind) () () () ∧ Found q l cap) ↔ Program.method q l cap := by
  cases q <;> exact found_iff

def Scenario (p : TypedRangeGate.Program) (e : Element) (f : Factory) :=
  let w := view .factory p.cells e f
  Found p.request (layout p.cells e f) w.capacity ∧
  (∀ le, ∃ h, Created .factory p.cells e f le h) ∧
  Trace (issue p w.length) start (expected p.expectTest).1 (expected p.expectTest).2

theorem visit_iff :
    (Trace (select p.request e) () () () ∧ Scenario p e f) ↔ Visit p e f := by
  constructor
  · rintro ⟨got,link,built,ran⟩
    refine ⟨method_iff.mp ⟨got,link⟩,?_,issue_iff.mp ran,
      fun plan t also => stops ran plan t (issue_iff.mpr also)⟩
    intro le
    obtain ⟨bytes,init⟩ := built le
    exact ⟨bytes,created_iff.mp init⟩
  · rintro ⟨method,built,ran,_⟩
    obtain ⟨got,link⟩ := method_iff.mpr method
    refine ⟨got,link,?_,issue_iff.mpr ran⟩
    intro le
    obtain ⟨bytes,init⟩ := built le
    exact ⟨bytes,created_iff.mpr init⟩

def Checked (p : TypedRangeGate.Program) :=
  Across p.family (factories .mutable) (fun e _ => select p.request e) (Scenario p)

theorem checked_iff : Checked p ↔ Passed p := across_iff (fun _ _ => visit_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRangeGate.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRangeGate.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedRangeGateComposition
