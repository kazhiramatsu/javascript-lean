import FlowErrorRenderInstance
import FlowSeries

/-!
The generic-call cases fetch the method before evaluating the literal
receiver. No per-assertion reset is allowed. Every successful step keeps
both prototype objects and appends one ordinary object to the store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorRenderComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.ErrorText (nameKey messageKey defaultName)
open Objects.Conversion (toStringKey)
open ErrorRender (V Store text initial make Input Assertion noGetters)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {call : Calls} {op : Methods} {v : V}
  {i : ObjectId} {x : Input} {a : Assertion} {k : Key} {n : Nat}

open ErrorRender (literal Prototypes)

def object (input : Input) : Code Store ObjectId := .read fun w =>
  let (obj,new) := w.allocate (literal input)
  .write new (.done obj)

theorem object_trace (input : Input) (w : Store) :
    Trace (object input) w w.nodes.length (w.allocate (literal input)).2 :=
  trace_iff.mpr rfl

def generic (methods : Methods) (dispatch : Calls) (input : Input) : Code Store V :=
  (read dispatch 1 toStringKey 1).bind fun fn =>
    (object input).bind fun obj =>
      require (fn = .object 2) (render methods dispatch obj)

theorem canonical (methods : Methods) (dispatch : Calls)
    (base : Prototypes h) (bound : x.valid = true) :
    Trace (generic methods dispatch x) h (text x.answer) (h.allocate (literal x)).2 := by
  have correct : (Assertion.mk x x.answer).ok = true :=
    by rw [Assertion.ok,Bool.and_eq_true]; exact ⟨bound,decide_eq_true rfl⟩
  obtain ⟨method,answer⟩ := (ErrorRender.checked base correct).2.2.2.2 methods dispatch
  refine bind_iff.mpr ⟨_,_,read_iff.mpr method,bind_iff.mpr ⟨_,_,object_trace _ _,?_⟩⟩
  rw [require,ite_eq_left rfl]
  exact render_iff.mpr (Objects.ErrorText.invoke_iff.mp answer)

def one (methods : Methods) (dispatch : Calls) (entry : Assertion) : Code Store Unit :=
  insist entry.input.valid <|
    (generic methods dispatch entry.input).bind fun actual =>
      require (actual = text entry.expect) (.done ())

theorem one_iff (base : Prototypes h) :
    Trace (one op call a) h () t ↔ a.ok = true ∧ t = (h.allocate (literal a.input)).2 := by
  rw [one,Assertion.ok,Bool.and_eq_true,decide_eq_true_eq,insist]
  cases valid : a.input.valid with
  | false =>
    rw [Trace,trace_iff]
    exact ⟨(fun eq => nomatch eq),fun eq => nomatch eq.1.1⟩
  | true =>
    rw [ite_eq_left rfl,bind_iff]
    constructor
    · rintro ⟨_,_,path,ok⟩
      obtain ⟨rfl,rfl⟩ := unique (canonical _ _ base valid) path
      rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff] at ok
      obtain ⟨eq,_,rfl⟩ := ok
      exact ⟨⟨rfl,Values.Datum.text.inj (Objects.Value.primitive.inj eq)⟩,rfl⟩
    · rintro ⟨⟨_,same⟩,rfl⟩
      refine ⟨_,_,canonical _ _ base valid,?_⟩
      rw [require,ite_eq_left (congrArg text same)]
      exact done_iff.mpr ⟨rfl,rfl⟩

def run (methods : Methods) (dispatch : Calls) := Flow.Series.compile (one methods dispatch)

variable {xs ys : List Assertion}

theorem append : Trace (run op call (xs ++ ys)) h () t ↔
    ∃ mid, Trace (run op call xs) h () mid ∧ Trace (run op call ys) mid () t :=
  Flow.Series.trace_append

theorem run_iff (base : Prototypes h) :
    Trace (run op call xs) h () t ↔
      ErrorRender.all xs = true ∧ ErrorRender.Sequence h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Trace,Flow.VM.execution_iff,run,Flow.Series.empty]
    exact ⟨fun eq => by cases eq;exact ⟨rfl,.empty⟩,fun ⟨_,seq⟩ => by cases seq;rfl⟩
  | cons entry tail ih =>
    rw [Trace,Flow.VM.execution_iff,run,Flow.Series.cons,ErrorRender.all,Bool.and_eq_true]
    constructor
    · rintro ⟨_,head,rest⟩
      obtain ⟨valid,rfl⟩ := (one_iff base).mp (Flow.VM.execution_iff.mpr head)
      obtain ⟨accepted,steps⟩ := (ih (base.preserve _)).mp (Flow.VM.execution_iff.mpr rest)
      exact ⟨⟨valid,accepted⟩,.more (ErrorRender.checked base valid) steps⟩
    · rintro ⟨⟨valid,accepted⟩,seq⟩
      cases seq with
      | more checked tail =>
        refine ⟨_,Flow.VM.execution_iff.mp ((one_iff base).mpr ⟨valid,?_⟩),
          Flow.VM.execution_iff.mp ((ih checked.2.2.2.1).mpr ⟨accepted,tail⟩)⟩
        exact (congrArg Prod.snd checked.1).symm

theorem growth (base : Prototypes h) (path : Trace (run op call xs) h () t) :
    t.nodes.length = h.nodes.length + xs.length :=
  ((run_iff base).mp path).2.growth

end JsProof.Test262.ErrorRenderComposition
