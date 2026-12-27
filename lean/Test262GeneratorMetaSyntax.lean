import Test262DefaultsSyntax
import Test262GlobalNames
import Test262PropertyHelper
import Test262ConstructorCalls

/-!
Synchronous generator creation and observable prototype chains.
Helper availability is supplied by the trusted metadata reader and
is checked independently of the syntax tree.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

abbrev V := Objects.Value
abbrev Store := Heap Unit

def ascii (s : String) : Text := (bytes s).map Char.toNat
def key (s : String) := Key.string (ascii s)
def tag := Key.symbol 0
def str (s : String) : V := .primitive (.text (ascii s))
def num (n : Nat) : V := .primitive (.number (.ofNat n))
def flag (b : Bool) : V := .primitive (.flag b)

inductive Helpers where
  | plain | property | ctor
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Method where
  | next | leave | raise
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.name : Method → String
  | .next => "next"
  | .leave => "return"
  | .raise => "throw"

inductive Body where
  | empty
  | capture (destination : String)
  | discard (parameter : String)
  | yieldNumber (n : Nat)
  | yieldSum (a b : String)
  deriving Repr, Lean.ToExpr

structure Code where
  parameters : List String := []
  body : Body := .empty
  deriving Repr, Lean.ToExpr

inductive Field where
  | reference (other : String)
  | method (generator : Bool)
  deriving Repr, Lean.ToExpr

inductive Test where
  | kind | negate | prototype | extensible | ownNames | ctor
  deriving Repr, Lean.ToExpr

inductive Term where
  | datum (d : Datum)
  | binding (x : String)
  | functionCtor
  | symbol
  | ordinary
  | generator (name : Option String) (body : Body)
  | literal (item : Option (String × Field))
  | field (base : Term) (k : Key)
  | call (callee : Term) (args : List Datum)
  | construct (name : String) (args : List Datum)
  | inspect (test : Test) (base : Term)
  | has (direct : Bool) (base : Term) (k : Key)
  | different (a b : Term)
  | instanceOf (a b : Term)
  deriving Repr, Lean.ToExpr

inductive Trial where
  | construct (x : String) (args : List Datum) (localVar : Option String)
  | noncallable (x : String)
  | restricted (x : String) (field : String) (write : Bool)
  | badReceiver (owner : String) (method : Method) (receiver : Term) (arg : Option Datum)
  | method (f it : String) (method : Method) (recover : Option (String × String))
  deriving Repr, Lean.ToExpr

inductive Probe where
  | descriptor (expected : Option Datum) (writable enumerable configurable : Bool)
  | hidden | readonly | configurable
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (name : String) (init : Term)
  | define (name : String) (generator : Bool) (body : Body)
  | assign (name : String) (rhs : Term)
  | replaceProto (name : String) (v : Datum)
  | invoke (call : Term)
  | same (a b : Term)
  | truth (a : Term)
  | throws (trial : Trial)
  | verify (obj : Term) (k : Key) (probe : Probe)
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .same _ _ | .truth _ | .throws _ | .verify _ _ _ => true
  | _ => false

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

theorem unpack {m : Option α} {k : α → Option β} {r}
    (ok : (m >>= k) = some r) : ∃ x, m = some x ∧ k x = some r := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

theorem repack {m : Option α} {k : α → Option β} {r x}
    (arg : m = some x) (run : k x = some r) : (m >>= k) = some r := by
  rw [arg]; exact run

theorem guarded {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) :
    b = true := by
  cases b with
  | false => cases ok
  | true => rfl
end JsProof.Test262.GeneratorMeta
