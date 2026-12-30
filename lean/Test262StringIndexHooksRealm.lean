import Test262DataViewPrimitiveRun
import Test262StringCallRealm
import Test262GeneratorMetaRealm

/-! Per-assertion projection. Hook functions have no parameters,
free mutable state or escaping objects. The same two function
declarations are visible in each assertion. Inert object fields
and callable fields have disjoint identities. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringIndexHooks
open Objects
open Values (Datum Text)
open PrimitiveHome (key)
open DataViewPrimitive (Log ResultHeap Reply Exception noGetter read record raise)

inductive Body where
  | give (d : Datum)
  | fresh
  | box (n : Nat)
  | custom
  | poison
  | self
  | ordinary
  deriving Lean.ToExpr

inductive Field where
  | data (d : Datum)
  | inert
  | method (b : Body)
  | poison
  deriving Lean.ToExpr

structure Hooks where
  exotic : Option Field := none
  numeric : Option Field := none
  string : Option Field := none
  deriving Lean.ToExpr

def symbol := Symbols.Constant.toPrimitive.id

def Field.value (id : ObjectId) : Field → Objects.Value
  | .data d => .primitive d
  | .inert => .object (id+10)
  | .method _ => .object id
  | .poison => .object 7

def insert (o : Object) (k : Key) (id : ObjectId) : Option Field → Object
  | none => o
  | some v => o.put k (.fresh (v.value id))

def receiver (p : Hooks) :=
  let exotic := insert {prototype := some 1} (.symbol symbol) 2 p.exotic
  let number := insert exotic Conversion.valueOfKey 3 p.numeric
  insert number Conversion.toStringKey 4 p.string

def plain : Object := {prototype := some 1}
def fn : Object := {prototype := some 19}
def ctor (e : Exception) := fn.put (key "prototype") (.data (.object e.prototype) true false false)

def realm (p : Hooks) : ResultHeap :=
  let sym := fn.put (key "toPrimitive") (.data (.symbol symbol) false false false)
  let stringProto := plain.put (key "indexOf") (BoxedBrand.link 17)
  ⟨[receiver p,DataViewPrimitive.prototype,fn,fn,fn,fn,fn,fn,
     Exception.custom.node,ctor .custom,Exception.harness.node,ctor .harness,
     plain,plain,plain,sym,stringProto,GeneratorMeta.fn 19 "indexOf" 1,plain,plain],[]⟩

def text (s : Text) := Objects.Value.primitive (.text s)

theorem selected (p : Hooks) (s : Text) :
    Get noGetter (realm p) 16 (key "indexOf") (text s) 1 (.normal (.object 17),realm p) ∧
    Get noGetter (realm p) 15 (key "toPrimitive") (.object 15) 1
      (.normal (.symbol symbol),realm p) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem exception_path (p : Hooks) (e : Exception) :
    Get noGetter (realm p) e.ctor (key "prototype") (.object e.ctor) 1
      (.normal (.object e.prototype),realm p) ∧
    Get noGetter (realm p) e.prototype DataViewPrimitive.constructorKey
      (.object e.prototype) 1 (.normal (.object e.ctor),realm p) := by
  cases e <;> exact ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.StringIndexHooks
