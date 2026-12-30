import Test262IntlIterableState
import NumberOrder

/-!
Method calls preserve the iterator identity. Only the value getter
uses an iterator result as this. The return callback performs the write
and then checks its inner assertion before returning undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIterable
open Values Objects


open Assignment.Closing (Hooks)
open Keyed.Constructor (doneKey valueKey)

def raiseCustom (h : Memory) : Reply :=
  let e := {blank with prototype:=some errorProto}
  let (id,t) := h.allocate e
  (.throwValue (.object id),emit t (.raised id))

def returnObject (h : Memory) (obj : Object) : Reply :=
  let (id,t) := h.allocate obj
  (.normal (.object id),t)

def yielded (v : V) :=
  (blank.put doneKey (.fresh (flag false))).put valueKey (.fresh v)
def trapping :=
  (blank.put doneKey (.fresh (flag false))).put valueKey (.accessor (some getterId) none true true)
def finished := blank.put doneKey (.fresh (flag true))

def select (trigger : Option (Nat × Action)) (n : Nat) :=
  match trigger with
  | none => none
  | some (k,act) => if (Number.ofNat n).strictEqual (.ofNat k) then some act else none

def advance (next : Next) (h : Memory) : Reply :=
  match update h with
  | none => stuck h
  | some t =>
    let n := t.extra.n
    match select next.trigger n with
    | some (.invalid v) => returnObject t (yielded (number v))
    | some .throwNext => raiseCustom t
    | some .throwValue => returnObject t trapping
    | none =>
      if (Number.ofNat n).lt (.ofNat next.limit) then
        returnObject t (yielded (.primitive (.text (digit n))))
      else returnObject t finished

def closing (expected : Nat) (h : Memory) : Reply :=
  match write h closedKey (flag true) with
  | none => stuck h
  | some t =>
    let u := emit t (.closed t.extra.n)
    if count u expected then (.normal .undef,u) else stuck u

def receiver (b : Body) (f : ObjectId) (h : Memory) : Reply :=
  if f = openId then
    let t := emit h .opened
    match b with
    | .acquireFailure => raiseCustom t
    | .series _ => (.normal source,t)
  else match b with
    | .acquireFailure => stuck h
    | .series next =>
      if f = nextId then advance next h
      else match next.closeAt with
        | none => stuck h
        | some expected => if f = closeId then closing expected h else stuck h

def call (b : Body) : Calls Log := fun f self args h =>
  if !args.isEmpty then stuck h
  else if f = getterId then
    match self with
    | .object id =>
      if id + 1 = h.nodes.length then raiseCustom (emit h (.accessed id))
      else stuck h
    | _ => stuck h
  else if self = source then receiver b f h else stuck h

def hooks (b : Body) : Hooks Log :=
  ⟨call b,fun _ f => decide (openId ≤ f ∧ f ≤ closeId)⟩

def consume (b : Body) (fuel : Nat) :=
  Intl.StringList.run (hooks b) symbol fuel source (initial b)

theorem captured (next : Next) :
    Spread.acquire (Iteration.operations (hooks (.series next)) true iteratorId symbol)
      (initial (.series next)) = .ready record (emit (initial (.series next)) .opened) := by
  cases next with
  | mk closeAt trigger limit => cases closeAt <;> rfl

theorem acquiredFailure :
    Spread.acquire (Iteration.operations (hooks .acquireFailure) true iteratorId symbol)
      (initial .acquireFailure) =
      .failed .iterator (some (.thrown (.object 9)))
        (raiseCustom (emit (initial .acquireFailure) .opened)).2 := rfl

theorem closeChecked {n : Nat} {h t : Memory}
    (ok : closing n h = (.normal .undef,t)) :
    ∃ u, write h closedKey (flag true) = some u ∧
      t = emit u (.closed u.extra.n) ∧ count t n = true := by
  rw [closing] at ok
  cases written : write h closedKey (flag true) with
  | none => rw [written] at ok; cases ok
  | some u =>
    rw [written] at ok
    by_cases yes : count (emit u (.closed u.extra.n)) n = true
    · change (if count (emit u (.closed u.extra.n)) n then _ else _) = _ at ok
      rw [ite_eq_left yes] at ok
      cases ok
      exact ⟨u,rfl,rfl,yes⟩
    · change (if count (emit u (.closed u.extra.n)) n then _ else _) = _ at ok
      rw [ite_eq_right yes] at ok
      cases ok

end JsProof.Test262.IntlIterable
