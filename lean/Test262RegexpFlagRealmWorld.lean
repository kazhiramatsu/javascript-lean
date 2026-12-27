import Test262RegexpFlagCall

/-! The two projected intrinsic tables use disjoint identity ranges.
Each retains the property selected from its own RegExp prototype.
The descriptor records are both built by the calling realm's Object
operation. A TypeError is built in the invoked getter's realm. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlagRealm
open Objects
open RegExpFlags (Flag)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)

inductive Side where
  | here | there
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Slot where
  | global | regexp | proto | getter | base | typeError | errorProto
  deriving Repr, Lean.ToExpr, DecidableEq

def index : Slot → Nat
  | .global => 0
  | .regexp => 1
  | .proto => 2
  | .getter => 3
  | .base => 4
  | .typeError => 5
  | .errorProto => 6

def address : Side → Slot → ObjectId
  | .here, k => index k
  | .there, k => 7 + index k

theorem distinct (u v : Slot) : address .here u ≠ address .there v := by
  have lt : index u < 7 := by cases u <;> decide
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_add_right 7 (index v)))

theorem same_side {r t : Side} (k : Slot) : address r k = address t k ↔ r = t := by
  cases r <;> cases t
  · exact iff_of_true rfl rfl
  · exact iff_of_false (distinct _ _) (by intro h; cases h)
  · exact iff_of_false (Ne.symm (distinct _ _)) (by intro h; cases h)
  · exact iff_of_true rfl rfl

structure Pair where
  localFlag : Flag
  remoteFlag : Flag
  deriving Repr, Lean.ToExpr

def Pair.atSide (p : Pair) : Side → Flag
  | .here => p.localFlag
  | .there => p.remoteFlag

def target (r : Side) := Descriptor.accessor (some (address r .getter)) none false true

def contents (p : Pair) (r : Side) : Slot → Object
  | .global => { properties := [
      (key "RegExp",BoxedBrand.link (address r .regexp)),
      (key "TypeError",BoxedBrand.link (address r .typeError))] }
  | .regexp => { properties := [
      (key "prototype",.data (.object (address r .proto)) false false false)] }
  | .proto => { prototype := some (address r .base), properties :=
      [((p.atSide r).key,target r)] }
  | .typeError => { properties := [
      (key "prototype",.data (.object (address r .errorProto)) false false false)] }
  | .errorProto => { properties := [
      (key "constructor",BoxedBrand.link (address r .typeError))] }
  | .base | .getter => {}

def block (p : Pair) (r : Side) : List Object :=
  [.global,.regexp,.proto,.getter,.base,.typeError,.errorProto].map (contents p r)

def initial (p : Pair) : Heap Unit := ⟨block p .here ++ block p .there,()⟩

def Standard (p : Pair) (h : Heap Unit) :=
  ∀ r k, h.node (address r k) = some (contents p r k)

theorem standard (p : Pair) : Standard p (initial p) := by
  intro r k
  cases r <;> cases k <;> rfl

theorem lookup {p : Pair} (h : Standard p t) (r : Side) :
    Reads t (address r .global) (key "RegExp") (.object (address r .regexp)) ∧
    Reads t (address r .regexp) (key "prototype") (.object (address r .proto)) ∧
    Reads t (address r .global) (key "TypeError") (.object (address r .typeError)) ∧
    Reads t (address r .typeError) (key "prototype") (.object (address r .errorProto)) :=
  ⟨IntrinsicOwn.reads (w:=true) (e:=false) (c:=true) (h r .global) rfl,
    IntrinsicOwn.reads (w:=false) (e:=false) (c:=false) (h r .regexp) rfl,
    IntrinsicOwn.reads (w:=true) (e:=false) (c:=true) (h r .global) rfl,
    IntrinsicOwn.reads (w:=false) (e:=false) (c:=false) (h r .typeError) rfl⟩

end JsProof.Test262.RegexpFlagRealm
