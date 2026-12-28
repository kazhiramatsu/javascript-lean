import Test262ArrayThisRead

/-!
Global variables and lexical storage are disjoint. The projected
realm allocates a method slot beside the unmodified species chain.
A prototype property belongs to the prototype and an own property
belongs to the actual instance.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayThis
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

def methodName : Method → String
  | .every => "every"
  | .someOf => "some"
  | .map => "map"
  | .filter => "filter"
  | .forEach => "forEach"
  | .reduce => "reduce"
  | .reduceRight => "reduceRight"
  | .find => "find"
  | .findIndex => "findIndex"
  | .findLast => "findLast"
  | .findLastIndex => "findLastIndex"

def methodId : ObjectId := 20
def resultKey := key "result"
def correctKey := key "innerThisCorrect"
def resKey := key "res"
def returnedKey := key "retVal"

def Site.receiver : Site → Object
  | .array => literal []
  | .inherited | .own => {prototype:=some repeated}
  | _ => plain

def Site.location : Site → ObjectId
  | .inherited => repeated
  | _ => expected

def Scope.owner : Scope → ObjectId
  | .custom => expected
  | .iife _ => global

def variableSlot (o : Object) (k : Key) (v : V) :=
  o.put k (.data v true true false)

def Form.instance : Form → Object
  | .explicit site .. => site.receiver
  | .shadow .custom .. => {prototype:=some repeated}
  | _ => plain

def Form.bindings : Form → Object
  | .strict b .. => variableSlot plain correctKey (flag b)
  | .explicit _ b .. => variableSlot (variableSlot plain resultKey .undef) resKey (flag b)
  | .compareGlobal _ => variableSlot plain (key "global") (.object global)
  | _ => plain

def Form.locals : Form → Object
  | .shadow _ prop _ localValue _ =>
    variableSlot (variableSlot plain resultKey .undef) (key prop) (flag localValue)
  | _ => plain

def Program.input (p : Program) := literal [some p.item]

def Program.base (p : Program) : Memory :=
  let h := realm p.input p.form.locals p.form.instance p.form.bindings plain {}
  let proto := IteratorCells.arrayPrototype.put (key (methodName p.method))
    (.data (.object methodId) true false true)
  ((h.setNode IteratorCells.Id.arrayProto proto).allocate plain).2

def Form.store : Form → Option (ObjectId × Key × V)
  | .explicit site _ b _ => some (site.location,resKey,flag b)
  | .shadow s x v .. => some (s.owner,key x,flag v)
  | _ => none

def Program.setup (p : Program) : Option Memory :=
  match p.form.store with
  | none => some p.base
  | some (i,k,v) => IteratorMutate.setValue p.base i k v

def Form.extra : Form → Option V
  | .strict _ _ acc _ => acc.map Value.primitive
  | .explicit .. => some (.object expected)
  | _ => none

def Form.directive : Form → Bool
  | .strict .. => true
  | _ => false

def Program.request (p : Program) : ArrayCallback.Request :=
  ⟨p.method,.object source,.object mapFn,p.form.extra⟩

theorem receiver_literal (p : Program) :
    Arrays.literal (some IteratorCells.Id.arrayProto) [some (.primitive p.item)] = some p.input ∧
    p.base.node source = some p.input ∧
    p.base.node expected = some p.form.instance ∧
    p.base.node global = some p.form.bindings ∧ p.base.node control = some p.form.locals :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem setup_assigned {p : Program} {h i k v} (ok : p.setup = some h)
    (write : p.form.store = some (i,k,v)) :
    Set IteratorCells.invoke p.base i k v (.object i) p.base.nodes.length (.normal true,h) := by
  rw [Program.setup,write] at ok
  exact IteratorMutate.assigned ok

theorem global_this (scope : Bool) (h : Memory) :
    ArrayCallback.BindsThis IteratorCells.box global h false .undef
      (.object (Scope.owner (.iife scope))) h := .undef

theorem distinct_storage (s : Scope) : control ≠ s.owner ∧ global ≠ expected := by
  cases s with
  | custom => exact ⟨by decide,by decide⟩
  | iife => exact ⟨show control ≠ global from by decide,by decide⟩

theorem inherits :
    Site.inherited.receiver.prototype = some repeated ∧
    Site.inherited.receiver.own resKey = none ∧ Site.inherited.location ≠ expected :=
  ⟨rfl,rfl,by decide⟩
end JsProof.Test262.ArrayThis
