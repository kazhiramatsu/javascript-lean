import FlowTypedRABResultOrder
import FlowTypedRABSequenceBatch

/-! The physical result has a single callback trail for both
constructors. Expose its validation and the dispatch on an inherited
typed method alongside the ordered species and copy programs. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeResults
open TypedRABResult (Operation Query callback inputs result plan Reads StoredResult Order Equality)
open TypedRABCallback (Memory initial sink)
open IteratorRegrow (Views)
open IteratorResize (Buffer Region Image)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow.Callback
open Flow (Runs)
open Objects.ArrayCallback (Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open ByteConversions (Column atIndex)
open DataViewFlow (Trace)
variable {q : Query} {op : Operation} {vs : Views} {e : Element} {le big derived : Bool}
  {b : Block} {r : Region} {s : Buffer} {i n : Nat} {xs ys : Column}
  {t : Trail TypedRABCallback.State}
open ResizeStable (validate validate_iff MethodAt)
variable {ds : List Operation}

def Branch (q : Query) (r : Region) (s : Buffer) (e : Element)
    (le : Bool) (b : Block) :=
  let w := r.record e b
  (s.size < r.endPos ∧ q.expected = none ∧ Trace (validate w) () .typeError ()) ∨
  ∃ n xs t, r.length s.size = some n ∧ q.expected = some xs ∧
    Trace (validate w) () (.normal w) () ∧
    ∀ derived, Trace (perform q.op r s e le b n xs derived) () t ()

theorem branch_iff (image : Image e le s b) :
    Branch q r s e le b ↔ TypedRABResult.Execution q r s e le b := by
  constructor
  · rintro (⟨short,miss,denied⟩|⟨n,xs,t,len,found,_,ran⟩)
    · exact .invalid short miss (validate_iff.mp denied)
    · exact .complete len found (fun d => (order_iff image len).mp (ran d))
  · intro run
    cases run with
    | invalid short miss denied => exact .inl ⟨short,miss,validate_iff.mpr denied⟩
    | complete len found ran =>
      have captured := (IteratorResize.measured image).trans len
      exact .inr ⟨_,_,_,len,found,validate_iff.mpr (TypedSpeciesDefault.valid_result captured),
        fun d => (order_iff image len).mpr (ran d)⟩

def Inspect (ds : List Operation) (vs : Views) (e : Element)
    (le : Bool) (s : Buffer) (b : Block) (q : Query) :=
  Image e le s b ∧ ds = [q.op] ∧ MethodAt e q.op.method ∧ Branch q (vs.get q.view) s e le b

theorem inspect_iff : Inspect ds vs e le s b q ↔ TypedRABResult.Inspected ds vs e le s b q := by
  let r := vs.get q.view
  have route := ResizeStable.method_iff (l:=⟨e,r.offset*e.bytes,r.count⟩) (m:=q.op.method)
  exact ⟨fun ⟨im,bound,lookup,ran⟩ => ⟨im,bound,route.mp lookup,(branch_iff im).mp ran⟩,
    fun h => ⟨h.image,h.bound,route.mpr h.inherited,(branch_iff h.image).mpr h.result⟩⟩

def query (ds : List Operation) (vs : Views) (e : Element) (s : Buffer) (q : Query) :
    Code Unit Unit :=
  let r := vs.get q.view
  require (ds = [q.op]) <| match q.expected with
    | none => require (s.size < r.endPos) (.done ())
    | some xs => Flow.Linear.fetch (r.length s.size) fun n =>
      (visit q.op r s (format e).big n xs).bind fun _ => .done ()

theorem query_seen (ran : Inspect ds vs e le s b q) :
    Trace (query ds vs e s q) () () () := by
  obtain ⟨_,bound,_,branch⟩ := ran
  rw [query,TypedArrayFactoryComposition.required]
  refine ⟨bound,?_⟩
  rcases branch with ⟨bad,miss,_⟩|⟨n,xs,t,len,found,_,seen⟩
  · rw [miss]
    exact TypedArrayFactoryComposition.required.mpr ⟨bad,Flow.VM.execution_iff.mpr .done⟩
  · have calls := (performed.mp (seen false)).2.1
    rw [found,Trace,Flow.VM.execution_iff]
    exact Flow.Linear.fetch_runs.mpr ⟨n,len,Runs.bind_iff.mpr
      ⟨t,(),Flow.VM.execution_iff.mp calls,.done⟩⟩

def lens (ds : List Operation) (vs : Views) :
    ResizeSequence.Lens (TypedRABResult.engine ds vs) :=
  ⟨Inspect ds vs,query ds vs,inspect_iff,fun _ ran => query_seen ran⟩

end JsProof.Test262.ResizeResults
