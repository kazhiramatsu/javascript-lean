import FlowKeyedEachEffects

/-!
The callback's return stops its own suffix without returning from
forEach. A throw also stops that suffix and retains the fault. A blocked
assertion has neither outcome. The frame can carry the last shift result
across a split in the middle of a callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEachComposition
open Values Objects Flow.Linear KeyedEach
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)
open KeyedGate (Trace)
variable {s t : KeyedEach.State} {h u : World} {x : String} {i : ObjectId} {v : V}
  {site : Site} {f : KeyedEach.Frame} {e : Entry} {err : Option Fault}
  {c : Call} {r : KeyedEach.History} {cmd : Command} {strict : Bool}
  {xs ys : List Command} {p : KeyedEach.Program}


abbrev Signal := KeyedEach.Flow

def inner (f : KeyedEach.Frame) : Inner → Plan Signal
  | .record mode => (push f mode).bind fun _ => .done (.proceed f)
  | .localShift => (array "expects" .shift []).bind fun v =>
    .done (.proceed {f with localValue := some v})
  | .compare same ref exp => (expected f exp).bind fun v =>
    insist (decide (decide (f.ref ref = v) = same)) (.done (.proceed f))
  | .update test cmp edits => (branch f test cmp edits).bind fun _ => .done (.proceed f)
  | .increment x => (increment x).bind fun _ => .done (.proceed f)
  | .raises e => .done (.stop (some e))
  | .returnTrue => .done (.stop none)

theorem inner_eq (f : KeyedEach.Frame) (op : Inner) (s : KeyedEach.State) :
    effect (inner f op) s = KeyedEach.inner s f op := by
  cases op with
  | record => rw [inner,Flow.Linear.resume,push_eq,KeyedEach.inner];rfl
  | localShift => rw [inner,Flow.Linear.sequence,array_eq,KeyedEach.inner];rfl
  | compare =>
    rw [inner,Flow.Linear.sequence,expected_eq,KeyedEach.inner]
    apply continue_eq;rintro ⟨v,t⟩
    dsimp only
    rw [Flow.Linear.test];rfl
  | update => rw [inner,Flow.Linear.resume,branch_eq,KeyedEach.inner];rfl
  | increment => rw [inner,Flow.Linear.resume,increment_eq,KeyedEach.inner];rfl
  | _ => rfl

theorem inner_iff {op : Inner} {out : Signal} :
    Trace (inner f op) s out t ↔ InnerStep s f out t op := by
  rw [Trace,trace_iff,inner_eq,KeyedEach.inner_iff]

def chunk : List Inner → Signal → Plan Signal
  | [],state => .done state
  | _::_,.stop err => .done (.stop err)
  | op::more,.proceed f => (inner f op).bind (chunk more)

theorem stopped (cmds : List Inner) (err : Option Fault) :
    chunk cmds (.stop err) = .done (.stop err) := by
  cases cmds <;> rfl

theorem chunk_eq (first second : List Inner) (state : Signal) (s : KeyedEach.State) :
    effect (chunk (first ++ second) state) s =
      (effect (chunk first state) s >>= fun r => effect (chunk second r.1) r.2) := by
  induction first generalizing state s with
  | nil => rfl
  | cons op rest ih =>
    cases state with
    | stop err =>
      rw [stopped,stopped]
      dsimp only [effect,Bind.bind,Option.bind]
      rw [stopped];rfl
    | proceed f =>
      rw [List.cons_append,chunk,chunk,Flow.Linear.sequence,Flow.Linear.sequence]
      cases effect (inner f op) s with
      | none => rfl
      | some pair => exact ih pair.1 pair.2

theorem chunk_append {first second : List Inner} {state out : Signal} :
    Trace (chunk (first ++ second) state) s out t ↔
    ∃ control u, Trace (chunk first state) s control u ∧ Trace (chunk second control) u out t := by
  rw [← KeyedSchedule.joined,Trace,Trace,trace_iff,trace_iff,Flow.Linear.sequence,chunk_eq]

def finish : Signal → Plan (Option Fault)
  | .stop err => .done err
  | .proceed _ => .done none

def body (f : KeyedEach.Frame) (cmds : List Inner) :=
  (chunk cmds (.proceed f)).bind finish

theorem body_eq (f : KeyedEach.Frame) (cmds : List Inner) (s : KeyedEach.State) :
    effect (body f cmds) s = KeyedEach.body s f cmds := by
  induction cmds generalizing s f with
  | nil => rfl
  | cons op rest ih =>
    rw [body,Flow.Linear.sequence,chunk,Flow.Linear.sequence,inner_eq,KeyedEach.body]
    cases KeyedEach.inner s f op with
    | none => rfl
    | some pair =>
      rcases pair with ⟨out,t⟩
      cases out with
      | stop =>
        dsimp only [Bind.bind,Option.bind]
        rw [stopped];rfl
      | proceed g =>
        have ran := ih g t
        rw [body,Flow.Linear.sequence] at ran
        exact ran

theorem body_iff {cmds : List Inner} :
    Trace (body f cmds) s err t ↔ Body s f cmds err t := by
  rw [Trace,trace_iff,body_eq,KeyedEach.body_iff]

end JsProof.Test262.KeyedEachComposition
