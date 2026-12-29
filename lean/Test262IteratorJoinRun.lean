import Test262IteratorJoinCalls

/-!
Each expression's syntactic request bound is used only by the
executable search. The final statement relation contains the exact
unbounded semantics and the observed completion and heap. A missing
callback cannot count as an expected exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorJoin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open Iteration
open Keyed.Constructor (nextKey)
open IteratorDraft (arrayProto valuesId arrayIterProto)
open GeneratorMeta (ascii fn hidden)

def bound (p : Program) : Receiver → Nat
  | .values xs => xs.length + 1
  | .direct =>
    match p.init with
    | .object ⟨.count n _,_⟩ => n + 1
    | .object ⟨.sequence ..,_⟩ => 3
    | _ => 1
  | .primitive _ | .symbol => 0

def matchesResult (expected : Expected) (out : Outcome State Text) : Bool :=
  match expected,out with
  | .text target,(.normal actual,_) => decide (actual = target)
  | .typeError,(.typeError,_) => true
  | .testError,(.throwValue (.object i),h) =>
    decide (Indexed.read h i (key "constructor") = some (.object testError))
  | _,_ => false

def field (s : State) : Flag → Bool
  | .called => s.called
  | .gotNext => s.gotNext
  | .calledReturn => s.calledReturn
  | .gotReturn => s.gotReturn

def inspect (h : Memory) : Action → Bool
  | .counter n => h.extra.calls == n
  | .flag f b => field h.extra f == b
  | .effects markers => decide (h.extra.effects = markers)
  | .join .. => false

def command (p : Program) (h : Memory) : Action → Option Memory
  | .join receiver sep expected => do
    let (v,t) ← select h receiver
    let out ← Join.run (ops p) t v sep.value (bound p receiver)
    guard (!out.2.extra.invalid && matchesResult expected out)
    return out.2
  | x => if inspect h x then some h else none

inductive Completed (p : Program) (h : Memory) : Action → Memory → Prop where
  | verify (ok : inspect h x = true) : Completed p h x h
  | invoke {sep : Item} (target : select h receiver = some (v,t))
      (run : Join.Executes (ops p) t v sep.value count out)
      (supported : out.2.extra.invalid = false)
      (agrees : matchesResult expected out = true) :
      Completed p h (.join receiver sep expected) out.2

def run (p : Program) : List Action → Memory → Option Memory
  | [],h => some h
  | x::xs,h => do run p xs (← command p h x)

inductive Trace (p : Program) : List Action → Memory → Memory → Prop where
  | done : Trace p [] h h
  | more : Completed p h x t → Trace p xs t u → Trace p (x::xs) h u

variable {p : Program} {x : Action} {xs : List Action} {h t : Memory}

private theorem not_true {b : Bool} (ok : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases ok

theorem command_sound (ok : command p h x = some t) : Completed p h x t := by
  cases x with
  | join receiver sep expected =>
    obtain ⟨⟨v,u⟩,target,ok⟩ := unpack ok
    obtain ⟨out,did,ok⟩ := unpack ok
    obtain ⟨_,safe,eq⟩ := unpack ok
    cases eq
    have tested := guarded safe
    rw [Bool.and_eq_true] at tested
    obtain ⟨_,_,ran⟩ := Join.run_iff.mp did
    exact .invoke target ran (not_true tested.1) tested.2
  | counter | effects | flag =>
    simp only [command] at ok
    split at ok
    next good => cases ok; exact .verify good
    next => cases ok

theorem run_sound (ok : run p xs h = some t) : Trace p xs h t := by
  induction xs generalizing h with
  | nil => cases ok; exact .done
  | cons _ _ ih =>
    obtain ⟨_,a,b⟩ := unpack ok
    exact .more (command_sound a) (ih b)

theorem test_error {i h} (agrees : matchesResult .testError (.throwValue (.object i),h) = true)
    (c : Calls State) :
    Get c h i (key "constructor") (.object i) h.nodes.length (.normal (.object testError),h) :=
  Indexed.get_data (of_decide_eq_true agrees) c

end JsProof.Test262.IteratorJoin
