import ObjectIteratorDirect
import Test262SmDelegateRead

/-!
Two pending non-throw transfers: break on the outer for-of, return on the suspended generator. The completion carrier distinguishes both payloads from thrown exceptions. The shared iterator machines, including ordinary method lookup and receiver-sensitive calls, verify their exact order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmBreak
open Objects
open Assignment.Closing (Hooks Closed close close_iff returnKey)
open GeneratorMeta (V flag)

inductive Pending where
  | returning | breaking

structure Log where
  closed : Nat
  events : List ObjectId := []

def number (v : Nat) : V := .primitive (.number (.ofNat v))

/-- Observed projection. IDs 0/1 are the shifting inner and outer iterators,
    2/3 their returns, 4/5 their next calls, 6/7 the result objects and
    8 the methods' receiver-preserving iterator function. -/
def iterator (fn release : ObjectId) : Object := {
  properties := [(.symbol 0,.fresh (.object 8)),
    (Keyed.Constructor.nextKey,.fresh (.object fn)),(returnKey,.fresh (.object release))]
}
def result (n : Nat) : Object := {
  properties := [(Keyed.Constructor.valueKey,.fresh (number n)),
    (Keyed.Constructor.doneKey,.fresh (flag false))]
}
def world (n : Nat) (log : Log) : Heap Log :=
  ⟨[iterator 4 2,iterator 5 3,{},{},{},{},result n,result n,{},{},{}],log⟩

def note (h : Heap Log) (id : ObjectId) : Heap Log :=
  {h with extra.events := h.extra.events ++ [id]}

def inner (fail : Option Nat) : Hooks Log where
  callable _ i := i == 8 || i == 4 || i == 2
  call
    | 8,.object 0,[],h => (.normal (.object 0),note h 8)
    | 4,.object 0,[],h => (.normal (.object 6),note h 4)
    | 2,.object 0,[],h =>
      let h := note h 2
      match fail with
      | none => (.normal (.object 9),{h with extra.closed := h.extra.closed+1})
      | some n => (.throwValue (number n),h)
    | _,_,_,h => (.throwValue .undef,note h 11)

def beginLoop (ops : Hooks Log) (i : ObjectId) (h : Heap Log) :
    Option (Iteration.Move × Heap Log) := do
  let .ready r t := Spread.acquire (Iteration.operations ops true i 0) h | none
  Iteration.step ops true r t

def outer (fail : Option Nat) : Hooks Log where
  callable _ i := i == 8 || i == 5 || i == 3
  call
    | 8,.object 1,[],h => (.normal (.object 1),note h 8)
    | 5,.object 1,[],h =>
      match beginLoop (inner fail) 0 (note h 5) with
      | some (.item _,t) => (.normal (.object 7),t)
      | _ => (.throwValue .undef,note h 11)
    | 3,.object 1,[],h =>
      match close (inner fail) (note h 3) 0 (.normal Pending.returning) with
      | some (.normal .returning,t) => (.normal (.object 10),t)
      | some (.throwValue err,t) => (.throwValue err,t)
      | _ => (.throwValue .undef,note h 11)
    | _,_,_,h => (.throwValue .undef,note h 11)

def suspended (n c : Nat) := world n ⟨c,[8,5,8,4]⟩
def exited (n c : Nat) := world n ⟨c,[8,5,8,4,3,2]⟩

theorem nested_yield (fail : Option Nat) (v c : Nat) :
    beginLoop (inner fail) 0 (world v ⟨c,[8,5]⟩) = some (.item (number v),suspended v c) ∧
    beginLoop (outer fail) 1 (world v ⟨c,[]⟩) = some (.item (number v),suspended v c) :=
  ⟨rfl,rfl⟩

theorem nested_break (v c : Nat) :
    Closed (inner none) (note (suspended v c) 3) 0 (.normal Pending.returning)
      (.normal .returning,exited v (c+1)) ∧
    Closed (outer none) (suspended v c) 1 (.normal Pending.breaking)
      (.normal .breaking,exited v (c+1)) :=
  ⟨close_iff.mp rfl,close_iff.mp rfl⟩

theorem nested_throw (v c err : Nat) :
    Closed (inner (some err)) (note (suspended v c) 3) 0 (.normal Pending.returning)
      (.throwValue (number err),exited v c) ∧
    Closed (outer (some err)) (suspended v c) 1 (.normal Pending.breaking)
      (.throwValue (number err),exited v c) :=
  ⟨close_iff.mp rfl,close_iff.mp rfl⟩

theorem previous_throw (v c err : Nat) (prior : V) :
    Closed (inner (some err)) (note (suspended v c) 3) 0
      (Completion.throwValue (A := Pending) prior) (.throwValue prior,exited v c) :=
  close_iff.mp rfl

end JsProof.Test262.SmBreak
