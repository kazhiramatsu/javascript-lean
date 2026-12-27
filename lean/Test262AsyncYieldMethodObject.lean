import ObjectAccess
import Test262ObjectValues
import Test262AsyncFromSyncAdapter

/-!
Delegating to an ordinary hand-written async iterator. The iterator method uses zero arguments. The cached next and each abrupt method use one. A throwing value access and the catch binding preserve the same token object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
open Objects
open GeneratorMeta (V key num flag)
abbrev Method := AsyncFromSync.Op

inductive Form where
  | caught (method : Method)
  | rawPromise | missingReturn | nullReturn | nullThrow | emptyArray
  deriving Lean.ToExpr, DecidableEq

inductive Event where
  | iterator
  | invoke (method : Method) (arg : V)
  | getReturn | getThrow | close
  | readDone (id : Nat)
  | readValue (id : Nat)
  | thrown (reason : V)
  | caught (reason : V)
  | forbidden (getter : Nat)
  | adapter
  deriving DecidableEq

abbrev Store := Heap (List Event)
abbrev Outcome := Objects.Outcome (List Event) V

def emit (h : Store) (e : Event) : Store := {h with extra := h.extra ++ [e]}

def asyncKey : Key := .symbol 0
def syncKey : Key := .symbol 1
def token : V := .object 3
def innerPromise : V := .object 4
def protocolError : V := .object 5
def typeErrorConstructor : V := .object 7

def getter (n : Nat) : Descriptor := .accessor (some n) none true true

def methods : Form → List (Key × Descriptor)
  | .caught .leave => [(key "return",.fresh (.object 12))]
  | .caught .raise => [(key "throw",.fresh (.object 13))]
  | .nullReturn => [(key "return",getter 14)]
  | .nullThrow => [(key "throw",getter 15),(key "return",getter 16)]
  | .rawPromise => [(key "return",getter 17),(key "throw",getter 18)]
  | _ => []

def source (f : Form) : Object :=
  {properties := [(asyncKey,.fresh (.object 10)),(key "next",.fresh (.object 11))] ++ methods f}

def record (value : Descriptor) : Object :=
  {properties := [(key "done",.fresh (flag false)),(key "value",value)]}

def firstRecord : Form → Object
  | .caught .next => record (getter 19)
  | .caught _ => record (.fresh .undef)
  | .rawPromise => record (.fresh innerPromise)
  | _ => record (.fresh (num 1))

/-- The group of ordinary slots 0–7 represents the delegate, both
result records, token, contained Promise, TypeError and its inherited
constructor. Callables are internal addresses, inaccessible as values
in the source other than through the specified method lookup. -/
def realm (f : Form) (prior : List Event := []) : Store :=
  ⟨[source f,firstRecord f,record (getter 19),{},{},{prototype := some 6},
    {properties := [(key "constructor",.data typeErrorConstructor true false true)]},{}],prior⟩

def call : Calls (List Event)
  | 10,.object 0,[],h => (.normal (.object 0),emit h .iterator)
  | 11,.object 0,[arg],h => (.normal (.object 1),emit h (.invoke .next arg))
  | 12,.object 0,[arg],h => (.normal (.object 2),emit h (.invoke .leave arg))
  | 13,.object 0,[arg],h => (.normal (.object 2),emit h (.invoke .raise arg))
  | 14,.object 0,[],h => (.normal (.primitive .null),emit h .getReturn)
  | 15,.object 0,[],h => (.normal (.primitive .null),emit h .getThrow)
  | 16,.object 0,[],h => (.normal .undef,emit h .getReturn)
  | 17,.object 0,[],h => (.throwValue (.object 8),emit h (.forbidden 17))
  | 18,.object 0,[],h => (.throwValue (.object 8),emit h (.forbidden 18))
  | 19,.object 1,[],h | 19,.object 2,[],h => (.throwValue token,emit h (.thrown token))
  | n,_,_,h => (.throwValue (.object (80+n)),emit h (.forbidden n))

def read (h : Store) (base : Nat) (k : Key) : Option Outcome :=
  get call h base k (.object base) h.nodes.length

def normal (r : Option Outcome) : Option (V × Store) := do
  let some (.normal v,h) := r | none
  return (v,h)

def getMethod (h : Store) (k : Key) : Option (Option Nat × Store) := do
  let (m,t) ← normal (read h 0 k)
  match m with
  | .primitive .null | .primitive .undef => pure (none,t)
  | .object id => pure (some id,t)
  | _ => none

def invoke (h : Store) (fn : Nat) (arg : V) : Option (Nat × Store) := do
  let (.normal (.object id),h) := call fn (.object 0) [arg] h | none
  return (id,h)

def initial (h : Store) : Option (Nat × Store) := do
  let (some fn,h) ← getMethod h asyncKey | none
  let (.normal (.object 0),h) := call fn (.object 0) [] h | none
  let (.object next,h) ← normal (read h 0 (key "next")) | none
  invoke h next .undef

/-- Only a not-done ordinary record belongs to this direct fragment.
IteratorValue can throw, in which case its heap is retained. -/
def inspect (h : Store) (id : Nat) : Option Outcome := do
  let (done,h) ← normal (read (emit h (.readDone id)) id (key "done"))
  guard (decide (done = flag false))
  read (emit h (.readValue id)) id (key "value")

def constructor (h : Store) : Option (V × Store) := normal (read h 5 (key "constructor"))

theorem first_method (f : Form) (prior : List Event) :
    initial (realm f prior) =
      some (1,realm f ((prior ++ [.iterator]) ++ [.invoke .next .undef])) := rfl

theorem throwing_read (prior : List Event) (f : Form) :
    inspect (realm f prior) 2 =
      some (.throwValue token,realm f (prior ++ [.readDone 2,.readValue 2,.thrown token])) := by
  have h : inspect (realm f prior) 2 =
      some (.throwValue token,realm f (((prior ++ [.readDone 2]) ++ [.readValue 2]) ++
        [.thrown token])) := rfl
  rw [h,List.append_assoc,List.append_assoc]
  rfl

theorem no_unwrap (prior : List Event) :
    inspect (realm .rawPromise prior) 1 =
      some (.normal innerPromise,realm .rawPromise ((prior ++ [.readDone 1]) ++ [.readValue 1])) :=
  rfl

theorem error_constructor (f : Form) (prior : List Event) :
    constructor (realm f prior) = some (typeErrorConstructor,realm f prior) := rfl

end JsProof.Test262.AsyncYieldMethod
