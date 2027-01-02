import FlowKeyedGroupingTick
import FlowLinearQuery

/-!
A finite replay returns the phase, result, valid rows and heap at
the stopping stage. A terminating grouped execution is equivalent to
a trace for some budget and also runs at every larger budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedGrouping
open Objects Flow.Linear
open Keyed.Groups (Mode Stage Frame Origin End Methods Request)
open KeyedGate (Trace)
variable {S : Type} {m : Mode} {ops : Methods S} {req : Request}
  {h t : Heap S} {p q : Frame m} {n : Nat} {out : End S m}


variable {a : Actions S}

def loop (req : Request) (ops : Methods S) (a : Actions S) :
    Nat → Frame m → Code (Heap S) (End S m)
  | 0,_ => .blocked "grouping budget exhausted"
  | n+1,f =>
    match Keyed.Groups.stopped f.stage with
    | some (phase,result) => .read fun h => .done ⟨phase,result,h,f.rows,f.valid⟩
    | none => (tick req ops a f).bind (loop req ops a n)

theorem loop_eq (ok : Models a ops) (req : Request) (n : Nat) (p : Frame m) (h : Heap S) :
    effect (loop req ops a n p) h =
      (Keyed.Groups.run req ops n h p).map fun r => (r,r.heap) := by
  induction n generalizing p h with
  | zero => rfl
  | succ n ih =>
    rw [loop,Keyed.Groups.run]
    cases Keyed.Groups.stopped p.stage with
    | some pair => cases pair;rfl
    | none =>
      dsimp only
      rw [Flow.Linear.sequence,tick_eq ok]
      cases Keyed.Groups.tick req ops h p with
      | none => rfl
      | some pair => rcases pair with ⟨q,t⟩;exact ih q t

theorem loop_iff (ok : Models a ops) :
    Trace (loop req ops a n p) h out t ↔
      Keyed.Groups.run req ops n h p = some out ∧ t = out.heap := by
  rw [Trace,trace_iff,loop_eq ok]
  cases Keyed.Groups.run req ops n h p with
  | none => exact ⟨(fun bad => nomatch bad),fun ⟨bad,_⟩ => nomatch bad⟩
  | some u =>
    constructor
    · intro e;cases e;exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩;cases eq;rfl

theorem complete (ok : Models a ops) (run : Keyed.Groups.Runs req ops h p out) :
    KeyedSet.Enough fun n => Trace (loop req ops a n p) h out out.heap := by
  obtain ⟨k,valid⟩ := run.complete
  exact ⟨k,fun n le => (loop_iff ok).mpr ⟨valid n le,rfl⟩⟩

theorem sound (ok : Models a ops) (ran : Trace (loop req ops a n p) h out t) :
    Keyed.Groups.Runs req ops h p out ∧ t = out.heap :=
  ⟨Keyed.Groups.run_sound ((loop_iff ok).mp ran).1,((loop_iff ok).mp ran).2⟩

theorem runs_iff (ok : Models a ops) :
    (∃ n, Trace (loop req ops a n p) h out out.heap) ↔
      Keyed.Groups.Runs req ops h p out :=
  ⟨fun ⟨_,ran⟩ => (sound ok ran).1,fun run => (complete ok run).once⟩

theorem unique (ok : Models a ops) {other : End S m} {fuel : Nat} {u : Heap S}
    (left : Trace (loop req ops a n p) h out t)
    (right : Trace (loop req ops a fuel p) h other u) :
    out = other ∧ t = u := by
  obtain ⟨one,rfl⟩ := sound ok left
  obtain ⟨two,rfl⟩ := sound ok right
  exact ⟨one.unique two,congrArg End.heap (one.unique two)⟩

def executeAt (req : Request) (ops : Methods S) (a : Actions S) (n : Nat)
    (p : Frame m) (h : Heap S) : Query.Op (End S m) :=
  (isolate h (loop req ops a n p)).bind fun (result,_) => .done result

theorem executeAt_eq (ok : Models a ops) (req : Request) (n : Nat) (p : Frame m) (h : Heap S) :
    Query.eval (executeAt req ops a n p h) = Keyed.Groups.run req ops n h p := by
  rw [executeAt,Query.bind,Query.run,loop_eq ok]
  cases Keyed.Groups.run req ops n h p <;> rfl

end JsProof.Test262.KeyedGrouping
