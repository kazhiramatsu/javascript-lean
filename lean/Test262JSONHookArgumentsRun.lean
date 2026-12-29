import Test262JSONHookArgumentsCall

/-! Each step inspects the receiver, the key and the cumulative count
after running the actual writer. It passes the entire updated state to
the next serialization. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONHookArguments
open Values (Number Text)
open JSONCallback (World)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Row where
  input : JSONStringValue.Term
  expected : Option Text
  number : Nat
  key : Text
  deriving Repr, Lean.ToExpr

def Row.invocation (q : Row) : JSONCallback.Invocation :=
  {value := .term q.input}

def Row.wants (q : Row) : Captures :=
  ⟨Number.ofNat q.number,.object target,.primitive (.text q.key)⟩

def step (w : World) (q : Row) : Option World := do
  let (reply,t) ← JSONCallback.call w q.invocation
  guard (decide (reply = .normal q.expected))
  let c ← replay t.heap.extra.calls
  guard (decide (c = q.wants))
  return t

def run (w : World) : List Row → Option World
  | [] => some w
  | q::qs => do run (← step w q) qs

inductive Sequence : World → List Row → World → Prop where
  | done : Sequence s [] s
  | more : JSONCallback.Called s q.invocation (.normal q.expected,t) →
      Updates t.heap.extra.calls q.wants → Sequence t qs u → Sequence s (q::qs) u

theorem sequence_ok {s qs u} (ok : run s qs = some u) : Sequence s qs u := by
  induction qs generalizing s with
  | nil => cases ok; exact .done
  | cons q qs ih =>
    rw [run] at ok
    obtain ⟨t,done,ok⟩ := bind_some_iff.mp ok
    unfold step at done
    obtain ⟨⟨reply,h⟩,called,done⟩ := bind_some_iff.mp done
    obtain ⟨_,same,done⟩ := bind_some_iff.mp done
    obtain ⟨c,replayed,done⟩ := bind_some_iff.mp done
    obtain ⟨_,observed,last⟩ := bind_some_iff.mp done
    cases last
    rw [of_decide_eq_true (acceptedGuard same)] at called
    rw [of_decide_eq_true (acceptedGuard observed)] at replayed
    exact .more (JSONCallback.called called) (updates replayed) (ih ok)

structure Program where
  name : String
  rows : List Row
  deriving Repr, Lean.ToExpr

def check (p : Program) := (run (initial p.name) p.rows).isSome

def Verified (p : Program) := ∃ t, Sequence (initial p.name) p.rows t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : run (initial p.name) p.rows with
  | none => rw [ran] at ok;cases ok
  | some t => exact ⟨t,sequence_ok ran⟩

end JsProof.Test262.JSONHookArguments
