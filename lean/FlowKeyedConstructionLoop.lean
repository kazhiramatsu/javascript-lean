import FlowKeyedConstructionTick
import FlowLinearQuery

/-!
Keep the terminal origin, the completion and the final heap together.
The finite loop uses the caller's exact budget. A derivation has a
trace for every sufficiently large budget, including any suffix run
after the first read or call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedConstruction
open Objects Flow.Linear
open Keyed.Constructor (Context Frame Action Origin Reason End)
open Assignment.Closing (Hooks)
open KeyedGate (Trace)
variable {S : Type} {ops : Hooks S} {ctx : Context} {h t : Heap S}
  {i : ObjectId} {p q : Frame} {n : Nat} {out : End S}


abbrev Exit := Origin × Reply

def loop (ctx : Context) (ops : Hooks S) : Nat → Frame → Code (Heap S) Exit
  | 0,_ => .blocked "constructor budget exhausted"
  | n+1,p =>
    match Keyed.Constructor.stopped p with
    | some result => .done result
    | none => (tick ctx ops p).bind (loop ctx ops n)

def encode (out : End S) : Exit × Heap S := ((out.phase,out.result),out.heap)

theorem loop_eq (ctx : Context) (ops : Hooks S) (n : Nat) (p : Frame) (h : Heap S) :
    effect (loop ctx ops n p) h = (Keyed.Constructor.run ctx ops n h p).map encode := by
  induction n generalizing p h with
  | zero => rfl
  | succ n ih =>
    rw [loop,Keyed.Constructor.run]
    cases Keyed.Constructor.stopped p with
    | some => rfl
    | none =>
      dsimp only
      rw [Flow.Linear.sequence,tick_eq]
      cases Keyed.Constructor.tick ctx ops h p with
      | none => rfl
      | some pair => rcases pair with ⟨q,t⟩;exact ih q t

def executeAt (ctx : Context) (ops : Hooks S) (n : Nat) (p : Frame) (h : Heap S) : Query.Op (End S) :=
  (isolate h (loop ctx ops n p)).bind fun ((phase,result),t) => .done ⟨phase,result,t⟩

theorem executeAt_eq (ctx : Context) (ops : Hooks S) (n : Nat) (p : Frame) (h : Heap S) :
    Query.eval (executeAt ctx ops n p h) = Keyed.Constructor.run ctx ops n h p := by
  rw [executeAt,Query.bind,Query.run,loop_eq]
  cases Keyed.Constructor.run ctx ops n h p <;> rfl

theorem loop_iff : Trace (loop ctx ops n p) h (out.phase,out.result) out.heap ↔
    Keyed.Constructor.run ctx ops n h p = some out := by
  rw [Trace,trace_iff,loop_eq]
  cases Keyed.Constructor.run ctx ops n h p with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad⟩
  | some u =>
    constructor
    · intro eq
      exact congrArg (fun pair : Exit × Heap S => some (End.mk pair.1.1 pair.1.2 pair.2))
        (Option.some.inj eq)
    · intro eq;cases eq;rfl

theorem complete (run : Keyed.Constructor.Runs ctx ops h p out) :
    KeyedSet.Enough fun n => Trace (loop ctx ops n p) h (out.phase,out.result) out.heap := by
  obtain ⟨k,valid⟩ := run.complete
  exact ⟨k,fun n le => loop_iff.mpr (valid n le)⟩

theorem sound (ran : Trace (loop ctx ops n p) h (out.phase,out.result) out.heap) :
    Keyed.Constructor.Runs ctx ops h p out :=
  Keyed.Constructor.run_sound (loop_iff.mp ran)

theorem runs_iff :
    (∃ n, Trace (loop ctx ops n p) h (out.phase,out.result) out.heap) ↔
    Keyed.Constructor.Runs ctx ops h p out :=
  ⟨fun ⟨_,ran⟩ => sound ran,fun run => (complete run).once⟩

theorem unique {other : End S} {m : Nat}
    (a : Trace (loop ctx ops n p) h (out.phase,out.result) out.heap)
    (b : Trace (loop ctx ops m p) h (other.phase,other.result) other.heap) :
    out = other := (sound a).unique (sound b)

end JsProof.Test262.KeyedConstruction
