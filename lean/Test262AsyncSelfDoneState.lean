import Test262AsyncSelf
import Test262AsyncPromise

/-!
A saved host completion and the replacement function have separate call logs. A successful drain must consume all reaction jobs, in order, even at the execution bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfDone
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)

abbrev lex := AsyncSelf.lex
abbrev void : Outcome := .fulfilled (.scalar .undef)

def encode : V → Option Async.Value
  | .primitive x => some (.scalar x)
  | .object i => some (.object i)
  | .symbol _ => none

def decode : Async.Value → Option V
  | .scalar x => some (.primitive x)
  | .object i => some (.object i)
  | _ => none

theorem faithful {x v} (ok : encode x = some v) : decode v = some x := by
  cases x <;> cases ok <;> rfl

structure Machine (α : Type) where
  world : World
  jobs : Async.State α := {}
  calls : List (List V) := []
  host : List (List V) := []

variable {α : Type}

def reserve (s : Machine α) : Nat × Machine α :=
  (s.jobs.fresh,{s with jobs := s.jobs.alloc})

theorem fresh (s : Machine α) :
    (reserve s).2.jobs.lookup (reserve s).1 = some (.pending []) ∧
    (reserve s).2.jobs.queue = s.jobs.queue := ⟨s.jobs.allocated,rfl⟩

def settle (i : Nat) (r : Outcome) (s : Machine α) : Option (Machine α) := do
  let jobs ← s.jobs.settle i r
  pure {s with jobs}

def subscribe (i : Nat) (k : α) (s : Machine α) : Option (Machine α) := do
  let jobs ← s.jobs.subscribe i k
  pure {s with jobs}

theorem appended {i s t k r} (ok : subscribe i k s = some (t : Machine α))
    (ready : s.jobs.lookup i = some (.settled r)) :
    t.jobs.queue = s.jobs.queue ++ [(k,r)] ∧
    t.jobs.unhandled = s.jobs.unhandled.erase i ∧ t.world = s.world ∧
    t.calls = s.calls ∧ t.host = s.host := by
  obtain ⟨j,sub,last⟩ := Assign.bind_some_iff.mp ok
  rw [Async.State.subscribe_settled ready k] at sub
  cases sub; cases last
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem notified {i s t r ks} (ok : settle i r s = some (t : Machine α))
    (pending : s.jobs.lookup i = some (.pending ks)) (legal : r.supported = true) :
    t.jobs.queue = s.jobs.queue ++ Async.jobs ks r ∧
    t.jobs.lookup i = some (.settled r) ∧ t.host = s.host := by
  obtain ⟨j,sent,last⟩ := Assign.bind_some_iff.mp ok
  rw [Async.State.settle_pending pending r legal] at sent
  cases sent; cases last
  exact ⟨rfl,s.jobs.put_here _ _,rfl⟩

abbrev Reaction (α : Type) := α → Outcome → Machine α → Option (Machine α)

def tail (s : Machine α) (rest : List (Job α)) : Machine α :=
  {s with jobs := {s.jobs with queue := rest}}

def drain (step : Reaction α) : Nat → Machine α → Option (Machine α)
  | 0,s => if s.jobs.queue.isEmpty then some s else none
  | n+1,s => match s.jobs.queue with
    | [] => some s
    | (k,r)::rest => do drain step n (← step k r (tail s rest))

inductive Fifo (step : Reaction α) : Machine α → Machine α → Prop where
  | nil (empty : s.jobs.queue = []) : Fifo step s s
  | run (next : s.jobs.queue = (k,r)::rest)
      (resume : step k r (tail s rest) = some t) (later : Fifo step t u) :
      Fifo step s u

theorem drained {step fuel s t} (ok : drain step fuel s = some (t : Machine α)) :
    Fifo step s t := by
  induction fuel generalizing s with
  | zero =>
    cases q : s.jobs.queue with
    | nil => rw [drain,q] at ok; cases ok; exact .nil q
    | cons => rw [drain,q] at ok; cases ok
  | succ n ih =>
    rw [drain] at ok
    cases q : s.jobs.queue with
    | nil => rw [q] at ok; cases ok; exact .nil q
    | cons pair rest =>
      obtain ⟨k,r⟩ := pair
      rw [q] at ok
      obtain ⟨a,act,last⟩ := Assign.bind_some_iff.mp ok
      exact .run q act (ih last)

theorem Fifo.consumed {step s t} (h : Fifo (α := α) step s t) :
    t.jobs.queue = [] := by
  induction h with
  | nil empty => exact empty
  | run _ _ _ ih => exact ih

def clean (i : Nat) (s : Machine α) : Option Unit := do
  guard (s.jobs.queue.isEmpty = true)
  guard (s.jobs.unhandled = [])
  guard (s.host = [[.undef]])
  match ← s.jobs.lookup i with
  | .settled r => guard (r = void)
  | _ => none

def Completed (i : Nat) (s : Machine α) :=
  s.jobs.queue = [] ∧ s.jobs.unhandled = [] ∧ s.host = [[.undef]] ∧
    s.jobs.lookup i = some (.settled void)

theorem completed {i s} (ok : clean i (s : Machine α) = some ()) :
    Completed i s := by
  obtain ⟨_,q,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,handled,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,host,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨p,result,last⟩ := Assign.bind_some_iff.mp rest
  refine ⟨?_,gate.mp handled,gate.mp host,?_⟩
  · have eq := gate.mp q
    cases h : s.jobs.queue with
    | nil => rfl
    | cons => rw [h] at eq; cases eq
  · cases p with
    | pending => cases last
    | settled r => cases gate.mp last; exact result

end JsProof.Test262.AsyncSelfDone
