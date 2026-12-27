import Test262DynamicArgumentLoad
import ObjectExoticPrimitive

/-!
Closed Script clients. Global bindings, namespace locals and iterator names are disjoint. Initializers build fresh data objects, closures returning closed values, or explicitly scoped import helpers. No ordinary object is shared between bindings. The root prototype is irrelevant for accesses to existing data properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument
open Values

inductive Ref where
  | literal (text : Text)
  | binding (x : String)
  deriving Repr

inductive Prototype where
  | base | array | function
  deriving Repr, DecidableEq

structure Override where
  owner : Prototype
  body : Ref
  deriving Repr

inductive Value where
  | scalar (d : Datum)
  | record (o : Objects.Object)
  | pair (left right : Text)
  | thunk (result : Value)
  | importer (operand : String)
  | generator (sent : Option Nat)
  | constructor (body : Ref)
  | tag
  deriving Repr

inductive Intro where
  | declare (mutable_ : Bool) (x : String) (init : Value)
  | freeze (x : String)
  | patch (override_ : Override)
  deriving Repr

inductive Place where
  | name (x : String)
  | property (x key : String)
  deriving Repr

inductive Field where
  | named (key : String)
  | index (ignored : List Nat) (last : Nat)
  deriving Repr

inductive Test where
  | bool (b : Bool)
  | name (x : String)
  | removeValue
  deriving Repr

inductive Expr where
  | path (x : String) (calls : Nat) (field : Option Field)
  | literal (ignored : List Nat) (last : Text)
  | append (left right : String)
  | logical (stop : Bool) (first : Test) (other : String)
  | branch (test : Test) (yes no : String)
  | assign (lhs : Place) (concat : Bool) (rhs : String)
  | array (item : Option String)
  | object (method : Option Ref)
  | arrow
  | tagged (tag : String) (text : Text)
  deriving Repr

structure Resume where
  factory : String
  iter : String
  declares : Bool
  expected : Option Nat
  arg : String
  deriving Repr

inductive Query where
  | direct (expr : Expr)
  | awaitText (x : String)
  | forward (fn : String)
  | construct (fn : String)
  | resume (g : Resume)
  deriving Repr

structure Segment where
  patch : Option Override
  name : String
  query : Query
  first : Claim
  second : Claim
  deriving Repr

structure Program where
  pre : List Intro
  fn : String
  body : List Segment
  deriving Repr

structure Cell where
  writable : Bool
  value : Value
  deriving Repr

structure State where
  vars : List (String × Cell) := []
  installed : List Override := []
  iterator : Option String := none
  deriving Repr

def selectCell (x : String) : List (String × Cell) → Option Cell
  | [] => none
  | (name,c) :: more => if x = name then some c else selectCell x more

def State.find (s : State) (x : String) := selectCell x s.vars

def State.rebind (s : State) (x : String) (c : Cell) := {s with vars := (x,c) :: s.vars}

theorem State.here (s : State) (x : String) (c : Cell) :
    (s.rebind x c).find x = some c := by
  unfold find rebind
  rw [selectCell,ite_eq_left rfl]

theorem State.elsewhere (s : State) (x y : String) (c : Cell) (diff : y ≠ x) :
    (s.rebind x c).find y = s.find y := by
  unfold find rebind
  rw [selectCell,ite_eq_right diff]

def name (x : String) := Realm.available x && x != "asyncTest"

def Intro.bound : Intro → Option String
  | .declare _ x _ => some x
  | _ => none

def Query.bound : Query → Option String
  | .resume g => if g.declares then some g.iter else none
  | _ => none

def Program.bound (p : Program) :=
  p.fn :: (p.pre.filterMap Intro.bound ++ p.body.map Segment.name ++
    p.body.filterMap (fun a => a.query.bound))

def Program.closed (p : Program) : Bool :=
  !p.body.isEmpty && Modules.distinct p.bound

def patch (s : State) : Option Override → State
  | none => s
  | some spec => { s with installed := spec :: s.installed }

def State.deref (s : State) : Ref → Option Text
  | .literal x => some x
  | .binding x => do
    let some ⟨_,.scalar (.text value)⟩ := s.find x | none
    return value

def State.text (s : State) (x : String) := s.deref (.binding x)

def key (x : String) := Objects.Key.string ((bytes x).map Char.toNat)
def data (v : Datum) := Objects.Descriptor.fresh (.primitive v)

def ordinary (entries : List (String × Datum)) : Objects.Object :=
  {properties := entries.map fun (x,v) => (key x,data v)}

end JsProof.Test262.DynamicArgument
