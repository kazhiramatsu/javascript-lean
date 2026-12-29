import Test262PromiseDictionaryTypesRead
import ObjectDelete
import ObjectKeys
import ObjectDefineOwn

/-!
Await Dictionary, October 27 2026, §§27.2.4.1 and 27.2.4.2. The promise capability is made first; lookup of the constructor resolve precedes the object test. Neither the ordinary Object prototype nor the Function prototype has its own 'resolve' or 'then' in a fresh realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryTypes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
open GeneratorMeta (fn functionProto)
def ctor : ObjectId := 2
def resolveMethod : ObjectId := 3
def custom : ObjectId := 4
def input : ObjectId := 5
def plain : Object := {prototype:=some 0}
def r := key "resolve"
def k := key "key"
def intrinsic := (fn functionProto "Promise" 1).put r
  (.data (.object resolveMethod) true false true)

def make (a : Argument) : Store :=
  let obj := match a with
    | .input n => plain.put k (.fresh (num n))
    | _ => plain
  ⟨[{},plain,intrinsic,fn functionProto "resolve" 1,fn functionProto "" 0,obj],()⟩

def change (h : Store) : Change → Option Store
  | .original => some h
  | .missing => do
    let (.normal true,t) ← Deletion.remove h ctor r | none
    return t
  | .null => do
    let current ← h.node ctor
    return h.setNode ctor (← Properties.define current r {value:=some (.primitive .null)})
  | .emptyResult => do
    let current ← h.node ctor
    return h.setNode ctor (← Properties.define current r {value:=some (.object custom)})

def read (h : Store) (target : ObjectId) (field : Key) : Option V := do
  let (.normal v,_) ← Objects.get (fun _ _ _ s => (.typeError,s)) h target field
    (.object target) h.nodes.length | none
  return v

def Argument.value : Argument → V
  | .literal d => .primitive d
  | .symbol => .symbol 0
  | .input _ => .object PromiseDictionaryTypes.input

inductive Cause where
  | notCallable (got : V)
  | notObject (arg : V)
  | notThenable (receiver : ObjectId) (arg : V) (slots : Nat)
  deriving Repr, DecidableEq

def arity : Variant → Nat
  | .all => 1
  | .settled => 2

def item (h : Store) (variant : Variant) (base method : ObjectId) : Option Cause := do
  let object ← h.node base
  let [field] := object.ownKeys | none
  let desc ← object.own field
  guard desc.enumerable
  let arg ← read h base field
  guard (method = custom)
  -- The replacement resolver returns a newly allocated empty ordinary object.
  let (output,t) := h.allocate plain
  let .primitive .undef ← read t output (key "then") | none
  return .notThenable ctor arg (arity variant)

def perform (op : Variant) (h : Store) (arg : V) (method : ObjectId) : Option Cause :=
  match arg with
  | .object base => item h op base method
  | x => some (.notObject x)

def gate (op : Variant) (edit : Change) (a : Argument) : Option Cause := do
  let h ← change (make a) edit
  let method ← read h ctor r
  match method with
  | .object i =>
    guard (i = resolveMethod ∨ i = custom)
    perform op h a.value i
  | v => return .notCallable v

theorem no_boxing (op : Variant) (d : Datum) :
    gate op .original (.literal d) = some (.notObject (.primitive d)) := rfl

theorem no_symbol_boxing (op : Variant) :
    gate op .original .symbol = some (.notObject (.symbol 0)) := rfl

theorem order (op : Variant) (d : Datum) :
    gate op .missing (.literal d) = some (.notCallable .undef) ∧
    gate op .null (.literal d) = some (.notCallable (.primitive .null)) := ⟨rfl,rfl⟩

theorem empty_result (op : Variant) (n : Nat) :
    gate op .emptyResult (.input n) = some (.notThenable ctor (num n) (arity op)) := rfl

def cause (op : Variant) (edit : Change) (a : Argument) : Option Cause :=
  match edit with
  | .missing => some (.notCallable .undef)
  | .null => some (.notCallable (.primitive .null))
  | _ =>
    match a with
    | .input n =>
      if edit = .emptyResult then some (.notThenable ctor (num n) (arity op)) else none
    | _ => some (.notObject a.value)

theorem gate_correct (op : Variant) (e : Change) (a : Argument) :
    gate op e a = cause op e a := by
  cases e <;> cases a <;> rfl
end JsProof.Test262.PromiseDictionaryTypes
