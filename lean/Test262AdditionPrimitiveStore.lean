import Test262CompoundArithmetic
import Test262GeneratorMetaRealm
import Test262SymbolIdentity
import Test262AsyncFromSyncSyntax
import ObjectDefineOwn
import ObjectRules
import ObjectTagBound
import ObjectArguments

/-!
The getter and method families define non-configurable accessors. The invocation and return families use assignment. Objects, callable closures and exceptions have separate identities. Runtime state records lexical globals and the order of observable user operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AdditionPrimitive
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken)

inductive Family where
  | getter | method | inspect | outcome
  deriving Repr, Lean.ToExpr

inductive Event where
  | access (owner : ObjectId)
  | own (owner : ObjectId)
  | valueOf (owner : ObjectId)
  | toString (owner : ObjectId)
  | raised (exception : ObjectId)

structure Capture where
  self : V
  arguments : ObjectId

structure State where
  family : Family
  log : Text := []
  count : Nat := 0
  left : Option Capture := none
  right : Option Capture := none
  payload : V := .undef
  callbacks : List (ObjectId × ObjectId) := []
  trace : List Event := []

abbrev Store := Heap State
abbrev Answer := Outcome State V
abbrev Result := Objects.Completion V

def primitive := Symbols.Constant.toPrimitive.id
def hookKey := Key.symbol primitive
def defaultHint := Conversion.Exotic.argument none

def blank : Object := {prototype := some 0}
def accessor (id : ObjectId) := blank.put hookKey (.accessor (some id) none false false)
def assigned (id : ObjectId) := blank.put hookKey (.fresh (.object id))

def slot (id : ObjectId) : Family → Object
  | .method | .getter => accessor id
  | .inspect | .outcome => assigned id

def root : Object := {properties := [
  hidden "valueOf" (.object 2) true,hidden "toString" (.object 3) true]}

def initial (f : Family) : Store :=
  ⟨[root,fn 0 "" 0,fn 1 "valueOf" 0,fn 1 "toString" 0,slot 6 f,slot 7 f,
    fn 1 "" 0,fn 1 "" 0,fn 1 "Test262Error" 1 [hidden "prototype" (.object 9) true false],
    {prototype := some 0,properties := [hidden "constructor" (.object 8) true]}],
    {family := f}⟩

def bare : Store := {initial .outcome with nodes := [root,fn 0 "" 0,blank]}

def inactive : Calls State := fun _ _ _ h => (.throwValue .undef,h)

theorem descriptor (id : ObjectId) :
    Properties.define blank hookKey {getter := some (some id)} = some (accessor id) ∧
    (accessor id).own hookKey = some (.accessor (some id) none false false) := ⟨rfl,rfl⟩

theorem assignment (id : ObjectId) :
    JsProof.Objects.Set inactive bare 2 hookKey (.object id) (.object 2) 2
      (.normal true,{bare with nodes := [root,fn 0 "" 0,assigned id]}) :=
  set_iff.mpr rfl

def note (h : Store) (e : Event) (label : Text := []) : Store :=
  {h with extra := {h.extra with trace := h.extra.trace ++ [e],log := h.extra.log ++ label}}

def append (h : Store) (o : Object) := (h.allocate o).2

def exception : Object :=
  {prototype := some 9,properties := [(key "message",.fresh (.primitive (.text [])))]}

def fail (h : Store) : Answer :=
  let (id,t) := h.allocate exception
  (.throwValue (.object id),note t (.raised id))

theorem allocated (h : Store) (o : Object) :
    h.node h.nodes.length = none ∧
    (append h o).node h.nodes.length = some o ∧
    (∀ j old, h.node j = some old → (append h o).node j = some old) :=
  ⟨h.allocate_fresh o,h.node_allocate o,fun _ _ hit => Heap.allocate_preserves hit _⟩

theorem fresh_error (h : Store) :
    (fail h).1 = .throwValue (.object h.nodes.length) ∧
    (fail h).2.node h.nodes.length = some exception ∧
    (fail h).2.extra.log = h.extra.log ∧ (fail h).2.extra.count = h.extra.count :=
  ⟨rfl,h.node_allocate exception,List.append_nil _,rfl⟩

def closure (h : Store) (owner : ObjectId) : Answer :=
  let (id,t) := h.allocate (fn 1 "" 0)
  (.normal (.object id),{t with extra := {t.extra with callbacks := (id,owner)::t.extra.callbacks}})

def captured : List (ObjectId × ObjectId) → ObjectId → Option ObjectId
  | [],_ => none
  | (i,owner)::xs,k => if i = k then some owner else captured xs k

theorem fresh_method (h : Store) (owner : ObjectId) :
    (closure h owner).1 = .normal (.object h.nodes.length) ∧
    (closure h owner).2.node h.nodes.length = some (fn 1 "" 0) ∧
    captured (closure h owner).2.extra.callbacks h.nodes.length = some owner := by
  refine ⟨rfl,h.node_allocate _,?_⟩
  change (if h.nodes.length = h.nodes.length then some owner else _) = _
  exact ite_eq_left rfl

end JsProof.Test262.AdditionPrimitive
