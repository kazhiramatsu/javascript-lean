import FlowTypedOfEditPort
import FlowTypedStaticEditRead
import FlowTypedFromEditFile

/-! Link the script's before/after observations to the intervening
machine run with the same destination, heap, and byte order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOfEditComposition
open TypedOfEdit
open TypedStaticEdit (Image)
open TypedFromEdit (Memory State emit unsupported)
open TypedFromEditComposition (edit edit_effect)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.Species (number)
open Flow.Linear (Code machine effect sequence fetch require onBlocked resume_effect)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedSequencePlans (Handler)
variable {h t : Memory} {p : TypedOfEdit.Program} {le : Bool} {z : End State}
open TypedStaticEditComposition (Rows rows_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedIntrinsic (Read trace_iff)
open TypedStaticGate.Id (typed ofFn)
open TypedFromEditComposition (offset no_count)

def Case (p : TypedOfEdit.Program) (le : Bool) (z : End State) :=
  TypedStorage.Returned q.project p.zero.capacity .length (number p.before.length) ∧
  Rows p.zero (q.layout le) 0 p.before ∧
  Flow.TypedSequence.Execution (Flow.TypedSequence.tick (port p le) (context p) (ops p le))
    (initial p) .start z ∧
  Trace (expect (Completed p le z)) () () () ∧
  TypedStorage.Returned q.project z.heap.extra.dest.capacity .length (number p.after.length) ∧
  Rows z.heap.extra.dest (q.layout le) 0 p.after

theorem case_iff : Case p le z ↔ OutcomeFacts p le z := by
  rw [Case,TypedStorage.returned_iff,rows_iff,Flow.TypedSequence.static_iff (models p le),
    expect_iff,TypedStorage.returned_iff,rows_iff]
  exact ⟨fun ⟨i,a,r,d,j,b⟩ => ⟨i,a,r,d,j,b⟩,
    fun h => ⟨h.beforeLength,h.before,h.called,h.done,h.afterLength,h.after⟩⟩

def Lookup (p : TypedOfEdit.Program) :=
  ∀ fn : Objects.Calls State,
    let h := initial p
    Read fn h typed (key "of") h.nodes.length (.normal (.object ofFn)) h ∧
    Read fn h ofFn (key "call") h.nodes.length (.normal (.object TypedFromEdit.fromCall)) h ∧
    Read fn h one Objects.Conversion.valueOfKey h.nodes.length (.normal (.object firstFn)) h ∧
    Read fn h two Objects.Conversion.valueOfKey h.nodes.length (.normal (.object secondFn)) h

theorem lookup_iff : Lookup p ↔ Method p := by
  apply forall_congr'
  intro fn
  exact and_congr trace_iff (and_congr trace_iff (and_congr trace_iff trace_iff))

def Checked (p : TypedOfEdit.Program) :=
  Trace (expect (Domain p)) () () () ∧
  Trace (TypedRegionComposition.construct p.region q.target offset) ()
    (.ok (p.zero.snap (q.layout false)).record) () ∧
  Lookup p ∧ ∀ le, ∃ z, Case p le z

theorem checked_iff : Checked p ↔ Passed p := by
  have good : TypedRegionComposition.Implements offset p.region :=
    no_count (fun _ => rfl) rfl
  rw [Checked,expect_iff,TypedRegionComposition.construct_iff good,lookup_iff]
  constructor
  · rintro ⟨size,created,look,orders⟩
    refine ⟨size,created,look,?_⟩
    intro le
    obtain ⟨z,r⟩ := orders le
    exact ⟨z,case_iff.mp r⟩
  · intro h
    refine ⟨h.inputs,h.created,h.methods,?_⟩
    intro le
    obtain ⟨z,r⟩ := h.orders le
    exact ⟨z,case_iff.mpr r⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedOfEdit.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedOfEdit.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedOfEditComposition
