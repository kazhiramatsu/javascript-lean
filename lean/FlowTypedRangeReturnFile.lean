import FlowTypedRangeReturnFinish
import FlowTypedRangeDetachSetup

/-! Check the observed receiver, write history and final bytes under
each permitted constructor, factory and hidden-length configuration. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeReturnComposition
open TypedRangeReturn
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
open TypedRangeComposition (step step_iff select Found found_iff Across across_iff sequence_iff
  present present_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedRangeDetach (layout active)
open ByteConversions (Column)
open Objects.DataViews (Bytes History zeros Encoding)
variable {p : TypedRangeReturn.Program} {e : Element} {f : Factory} {n : Nat}
  {w : Witness} {le : Bool} {log prior : History} {mem : Bytes} {r : Row} {k : Family}
  {q : Request} {plan : Command} {x : Datum} {v : V}
open TypedRangeDetachComposition (Configured configured_iff)

theorem method_iff {l : TypedArrayStates.Layout} {cap : Capacity} :
    (Trace (select q l.kind) () () () ∧ Found q l cap) ↔ Method q l cap := by
  cases q <;> exact found_iff

def RowReady (k : Family) (e : Element) (f : Factory) (r : Row) :=
  let selected := r.data.choose f
  let w := active r.data.size e selected
  Configured r.data.size e selected ∧
    Found r.request (layout r.data.size e selected) w.capacity ∧
    Trace (expect ((r.data.values k).length = r.data.size)) () () () ∧
    Finalized r k w

theorem row_iff : (Trace (select r.request e) () () () ∧ RowReady k e f r) ↔ r.passed k e f := by
  constructor
  · rintro ⟨get,built,method,size,last⟩
    exact ⟨configured_iff.mp built,method_iff.mp ⟨get,method⟩,expect_iff.mp size,
      finalized_iff.mp last⟩
  · rintro ⟨built,method,size,last⟩
    obtain ⟨get,known⟩ := method_iff.mpr method
    exact ⟨get,configured_iff.mpr built,known,expect_iff.mpr size,finalized_iff.mpr last⟩

def rows (p : TypedRangeReturn.Program) (e : Element) (_ : Factory) :=
  Flow.Series.compile (fun r : Row => select r.request e) p.rows

def Scenario (p : TypedRangeReturn.Program) (e : Element) (f : Factory) :=
  (p.hidden = true → f = .passthrough ∧ Protected e) ∧
    ∀ r ∈ p.rows, RowReady p.family e f r

theorem visit_iff : (Trace (rows p e f) () () () ∧ Scenario p e f) ↔ Visit p e f := by
  rw [rows,TypedArrayVisits.each,Scenario,Visit,sequence_iff]
  constructor
  · rintro ⟨run,factory,checks⟩
    exact ⟨fun h => ⟨(factory h).1,protected_iff.mp (factory h).2⟩,
      fun r m => row_iff.mp ⟨run r m,checks r m⟩⟩
  · rintro ⟨factory,all⟩
    exact ⟨fun r m => (row_iff.mpr (all r m)).1,
      fun h => ⟨(factory h).1,protected_iff.mpr (factory h).2⟩,
      fun r m => (row_iff.mpr (all r m)).2⟩

def Checked (p : TypedRangeReturn.Program) :=
  Trace (present p.rows) () () () ∧ Across p.family p.factories (rows p) (Scenario p)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,present_iff,across_iff (goal:=Visit p) (fun _ _ => visit_iff)]
  exact ⟨fun ⟨live,all⟩ => ⟨live,all⟩,fun ok => ⟨ok.nonempty,ok.all⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRangeReturn.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRangeReturn.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedRangeReturnComposition
