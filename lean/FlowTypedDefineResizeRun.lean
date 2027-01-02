import FlowTypedDefineResizeResult

/-! An optional initial resize, the resize inside key coercion, and
the final define all share one block. The second resize updates the
target before the validity check, including on the exception path. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineResizeComposition
open TypedViewPlan TypedViewComposition TypedDefineResize
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open TypedResizeComposition (adjust adjust_iff snapshot snapshot_iff)
variable {e : Element} {le : Bool} {b c : Block} {i n : Nat}
  {p : TypedDefineResize.Program} {a : Case}
open Flow.Linear (isolate isolate_iff require require_iff)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedViewKey (realm)
open Flow (Runs)
variable {u : Block} {prior : Option Nat}

def prepare (e : Element) : Option Nat → Code Block Unit
  | none => .done ()
  | some n => (isolate () (natural (n*e.bytes))).bind fun _ =>
      assertResult (adjust 0 (n*e.bytes) true) true

theorem prepare_iff : Trace (prepare e prior) (first e) () b ↔ Prepared e prior b := by
  cases prior with
  | none =>
    rw [prepare,Trace,Flow.VM.execution_iff]
    exact ⟨fun ok => by cases ok; exact .unchanged,fun ok => by cases ok; exact .done⟩
  | some n =>
    rw [prepare,Trace,Flow.VM.execution_iff,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟨⟩,⟨⟩⟩,_,pre,last⟩
      obtain ⟨read,rfl⟩ := isolate_iff.mp pre
      exact .moved (natural_iff.mp (Flow.VM.execution_iff.mpr read))
        (adjust_iff.mp (assert_iff.mp (Flow.VM.execution_iff.mpr last)))
    · intro ok
      cases ok with
      | moved size change =>
        exact ⟨((),()),_,isolate_iff.mpr
          ⟨Flow.VM.execution_iff.mp (natural_iff.mpr size),rfl⟩,
          Flow.VM.execution_iff.mp (assert_iff.mpr (adjust_iff.mpr change))⟩

def resizeKey (e : Element) (a : Case) : Code Block Unit :=
  .read fun b =>
    (isolate (realm b) (convert (a.during*e.bytes) a.index)).bind fun
      | (.normal k,h) =>
        require (k = indexKey a.index) (.write h.extra (.done ()))
      | _ => .blocked "conversion failed"

theorem resizeKey_trace
    (got : Trace (convert (a.during*e.bytes) a.index) (realm b)
      (.normal (indexKey a.index)) (realm c)) :
    Trace (resizeKey e a) b () c := by
  rw [Trace,Flow.VM.execution_iff,resizeKey,Runs.read_iff,Runs.bind_iff]
  exact ⟨(.normal (indexKey a.index),realm c),b,
    isolate_iff.mpr ⟨Flow.VM.execution_iff.mp got,rfl⟩,
    require_iff.mpr ⟨rfl,.write .done⟩⟩

def run (e : Element) (le : Bool) (a : Case) :=
  (prepare e a.prior).bind fun _ =>
    (resizeKey e a).bind fun _ => finish a e le a.goal

def Timed (e : Element) (le : Bool) (a : Case) (b c u : Block) :=
  Trace (prepare e a.prior) (first e) () b ∧
  Trace (snapshot e le (before a.prior) b) () () () ∧
  Trace (natural (a.during*e.bytes)) () () () ∧
  Trace (adjust 0 (a.during*e.bytes) true) b true c ∧
  Trace (convert (a.during*e.bytes) a.index) (realm b)
    (.normal (indexKey a.index)) (realm c) ∧
  Trace (snapshot e le a.current c) () () () ∧ Answer a e le c a.goal u

theorem timed (ok : Timed e le a b c u) : Trace (run e le a) (first e) () u := by
  obtain ⟨start,_,_,_,key,_,done⟩ := ok
  rw [run,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  exact ⟨(),b,Flow.VM.execution_iff.mp start,Runs.bind_iff.mpr
    ⟨(),c,Flow.VM.execution_iff.mp (resizeKey_trace key),
      Flow.VM.execution_iff.mp (answered done)⟩⟩

def Tested (a : Case) (e : Element) (le : Bool) :=
  Ready [a.site] e le ∧ ∃ b c u,
    Timed e le a b c u ∧ Trace (run e le a) (first e) () u

theorem tested_iff : Tested a e le ↔ Ran a e le := by
  rw [Tested,ready_iff,Ran]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨b,c,u,⟨prep,pre,width,resize,key,post,done⟩,_⟩
    exact ⟨b,c,prepare_iff.mp prep,snapshot_iff.mp pre,natural_iff.mp width,adjust_iff.mp resize,
      convert_iff.mp key,snapshot_iff.mp post,answer_iff.mp ⟨u,done⟩⟩
  · rintro ⟨b,c,prep,pre,width,resize,key,post,done⟩
    obtain ⟨u,last⟩ := answer_iff.mpr done
    have proof : Timed e le a b c u :=
      ⟨prepare_iff.mpr prep,snapshot_iff.mpr pre,natural_iff.mpr width,adjust_iff.mpr resize,
        convert_iff.mpr key,snapshot_iff.mpr post,last⟩
    exact ⟨b,c,u,proof,timed proof⟩

end JsProof.Test262.TypedDefineResizeComposition
