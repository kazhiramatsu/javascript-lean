import Test262IntlIterableSyntax
import ObjectArrayCreate
import Test262IntlIterableCounter
import ObjectIntlStringItems

/-!
Only references passed to or returned from the sync iterator protocol
are in this projection. Track this.count both as a data property and
as a checked small numeral. Unsupported calls set a sticky invalid bit.
A callback assertion failure cannot be mistaken for the pending TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIterable
open Values Objects


open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (returnKey)

abbrev V := Objects.Value
def key (name : String) := Key.string ((bytes name).map Char.toNat)
def flag (b : Bool) : V := .primitive (.flag b)
def number (n : Nat) : V := .primitive (.number (.ofNat n))
def iteratorId := 1
def openId := 2
def nextId := 3
def getterId := 4
def closeId := 5
def errorProto := 6
def errorCtor := 7
def arrayProto := 8
-- The protocol uses Symbol.iterator in every realm.
def symbol := 4
def countKey := key "count"
def closedKey := key "returnIsCalled"
def source : V := .object iteratorId
def record : Iteration.Record := ⟨iteratorId,.object nextId⟩

inductive Event where
  | opened
  | produced (count : Nat)
  | accessed (id : ObjectId)
  | closed (count : Nat)
  | raised (id : ObjectId)
  deriving DecidableEq, Repr

structure Log where
  n : Nat := 0
  valid : Bool := true
  events : List Event := []

abbrev Memory := Heap Log
abbrev Reply := Outcome Log V

def emit (h : Memory) (e : Event) := {h with extra:={h.extra with events:=h.extra.events ++ [e]}}
def stuck (h : Memory) : Reply := (.typeError,{h with extra:={h.extra with valid:=false}})

def blank : Object := {prototype:=some 0}
def literal (b : Body) :=
  let o := blank.put (.symbol symbol) (.fresh (.object openId))
  match b with
  | .acquireFailure => o
  | .series next =>
    let o := if next.closeAt.isSome then o.put returnKey (.fresh (.object closeId)) else o
    let o := o.put countKey (.fresh (number 0))
    let o := if next.closeAt.isSome then o.put closedKey (.fresh (flag false)) else o
    o.put nextKey (.fresh (.object nextId))

def custom := blank.put (key "prototype") (.data (.object errorProto) true false false)
def proto := blank.put (key "constructor") (.data (.object errorCtor) true false true)
def initial (b : Body) : Memory := ⟨[{},literal b,blank,blank,blank,blank,proto,custom,Arrays.build (some 0) 0 []],{}⟩

def silent : Calls Log := fun _ _ _ h => stuck h
def read (h : Memory) (k : Key) (v : V) : Bool :=
  match Objects.get silent h iteratorId k source 2 with
  | some (.normal x,_) => decide (x = v)
  | _ => false

def count (h : Memory) (n : Nat) := read h countKey (number n)
def write (h : Memory) (k : Key) (v : V) : Option Memory := do
  let (.normal true,t) ← Objects.set silent h iteratorId k v source 2 | none
  return t

def update (h : Memory) : Option Memory :=
  if h.extra.n < 8 ∧ count h h.extra.n then do
    let t ← write h countKey (number (h.extra.n+1))
    return emit {t with extra:={t.extra with n:=h.extra.n+1}} (.produced (h.extra.n+1))
  else none

structure Updated (h t : Memory) : Prop where
  exactNumber : Incremented h.extra.n
  checked : count h h.extra.n = true
  step : ∃ u, Objects.set silent h iteratorId countKey (number (h.extra.n+1)) source 2 =
    some (.normal true,u) ∧ t = emit {u with extra:={u.extra with n:=h.extra.n+1}} (.produced (h.extra.n+1))

theorem updated {h t : Memory} (ok : update h = some t) : Updated h t := by
  rw [update] at ok
  split at ok
  · next small =>
    obtain ⟨v,made,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    rw [write] at made
    obtain ⟨⟨c,u⟩,set,done⟩ := Assign.bind_some_iff.mp made
    cases c with
    | normal b =>
      cases b <;> cases done
      exact ⟨incremented small.1,small.2,_,set,rfl⟩
    | _ => cases done
  · cases ok

end JsProof.Test262.IntlIterable
