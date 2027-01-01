import FlowTypedArrayBigConversionCast
import FlowTypedIndexQuery
import FlowSeries
import Test262TypedArrayBigRun

/-! Write and read operations share one concrete heap. Check the
completion after each mutation. An invalid numeric key still runs
the conversion but cannot modify a backing byte. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedArrayBigConversionComposition
open TypedArrayBigConversion
open TypedArrayWrite (Layout fromView fromHeap)
open Flow.Linear (Code machine expansion fetch require)
open Flow (Runs)
variable {S : Type} {c : Layout} {s t : TypedArrayWrite.State S}
  {n : Values.Number} {x : Operand} {answer : Verdict}
open TypedArrayUpdate (numeric numeric_iff Preserves)
variable {op : TypedArrayBigConversion.Op} {xs ys : List TypedArrayBigConversion.Op}

def accept (expected actual : Verdict) : Code (TypedArrayWrite.State S) Unit :=
  match expected,actual with
  | .success,.success | .typeError,.typeError | .syntaxError,.syntaxError => .done ()
  | _,_ => .blocked "unexpected assignment completion"

theorem accept_iff {result : Verdict} :
    Runs machine (accept answer result) s () t ↔ answer = result ∧ s = t := by
  cases answer <;> cases result <;>
    first
    | exact ⟨fun ran => by cases ran; exact ⟨rfl,rfl⟩,fun ⟨_,eq⟩ => eq ▸ .done⟩
    | exact ⟨fun bad => (by cases bad),fun bad => (by cases bad.1)⟩

def command (c : Layout) : TypedArrayBigConversion.Op → Code (TypedArrayWrite.State S) Unit
  | .query q => .read fun r =>
      Flow.Linear.ask (TypedArrayIndexComposition.query (c.snapshot r) q) fun _ => .done ()
  | .write key x expected =>
      require (TypedArrayWrite.isBig c.view.element = true) <|
        fetch (numeric key) fun index => (store c index x).bind (accept expected)

theorem command_iff :
    Runs machine (command c op) s () t ↔ Transition c s op t := by
  cases op with
  | query q =>
    rw [command,Runs.read_iff,Flow.Linear.ask_iff]
    constructor
    · rintro ⟨⟨⟩,ran,last⟩
      cases last
      exact .query (TypedArrayIndexComposition.query_iff.mp (Flow.Linear.Query.trace.mp ran))
    · intro step
      cases step with
      | query result =>
        exact ⟨(),Flow.Linear.Query.trace.mpr (TypedArrayIndexComposition.query_iff.mpr result),.done⟩
  | write key x expected =>
    rw [command,Flow.Linear.require_iff,Flow.Linear.fetch_runs]
    constructor
    · rintro ⟨big,_,tag,ran⟩
      obtain ⟨_,_,cast,checked⟩ := Runs.bind_iff.mp ran
      obtain ⟨rfl,rfl⟩ := accept_iff.mp checked
      exact .write big (numeric_iff.mp tag) (store_iff.mp cast)
    · intro step
      cases step with
      | write big tag result =>
        exact ⟨big,_,numeric_iff.mpr tag,Runs.bind (store_iff.mpr result) (accept_iff.mpr ⟨rfl,rfl⟩)⟩

def Trace (c : Layout) (s : TypedArrayWrite.State S) (xs : List TypedArrayBigConversion.Op)
    (t : TypedArrayWrite.State S) :=
  Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile (command c) xs) s)
    (Flow.VM.start (.done ()) t)

theorem trace_iff : Trace c s xs t ↔ TypedArrayBigConversion.Trace c s xs t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun ran => by cases ran; rfl⟩
  | cons op xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,step,more⟩
      exact .next (command_iff.mp step) (ih.mp more)
    · intro ran
      cases ran with
      | next step more => exact ⟨_,command_iff.mpr step,ih.mpr more⟩

theorem append_iff :
    Trace c s (xs ++ ys) t ↔ ∃ mid, Trace c s xs mid ∧ Trace c mid ys t :=
  Flow.Series.trace_append

theorem Trace.preserves (ran : Trace c s xs t) : Preserves c s t :=
  (trace_iff.mp ran).preserves

end JsProof.Test262.TypedArrayBigConversionComposition
