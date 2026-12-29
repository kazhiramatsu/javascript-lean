import Test262IteratorLazy
import Test262IteratorLive
import Test262IteratorEager
import ObjectProxySet

/-! Finite dense array streams and Iterator subclasses. Public fields
are defined after super(), in source order. The counter is a writable
own data property distinct from the optional close flag. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorQuota
open Objects Values
open IteratorTrace (Memory Cell)
open IteratorClosure (Field)
open IteratorStream (create listProto)
open GeneratorMeta (V key)

inductive Body where
  | constant (done : Bool) (value : Datum)
  | count (start upper : Nat)
  deriving Repr, Lean.ToExpr

structure Closing where
  field : Field
  parameter : Bool
  deriving Repr, Lean.ToExpr

inductive Source where
  | array (items : List Nat)
  | custom (body : Body) (closing : Option Closing)
  deriving Repr, Lean.ToExpr

def counterKey := key "counter"
def number (n : Nat) : V := .primitive (.number (.ofNat n))
def stream (xs : List Nat) := xs.map fun n => Datum.number (.ofNat n)
def fields (c : Option Closing) := c.map Closing.field

def init (h : Memory) (i : ObjectId) : Body → Option Memory
  | .constant _ _ => some h
  | .count start _ => do
    let (.normal true,t) ← Proxies.ordinaryDefine .fresh counterKey (number start) h i | none
    return t

inductive Initialized (h : Memory) (i : ObjectId) : Body → Memory → Prop where
  | constant : Initialized h i (.constant done value) h
  | field : Proxies.ordinaryDefine .fresh counterKey (number start) h i = some (.normal true,t) →
      Initialized h i (.count start upper) t

theorem initialized {h i b t} (ok : init h i b = some t) : Initialized h i b t := by
  cases b with
  | constant => cases ok; exact .constant
  | count =>
    rw [init] at ok
    obtain ⟨_,defined,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next eq => cases eq; cases rest; exact .field defined
    · cases rest

def setup (h : Memory) : Source → Option (ObjectId × Memory)
  | .array xs => do
    let (.object i,t) := create h listProto (stream xs) | none
    return (i,t)
  | .custom body c => do
    let (cls,t) ← IteratorLazy.declare h (fields c)
    let (i,u) ← IteratorLazy.create t cls none
    let v ← init u i body
    return (i,← IteratorClosure.initializeField v i (fields c))

inductive Prepared (h : Memory) : Source → ObjectId → Memory → Prop where
  | dense : create h listProto (stream xs) = (.object i,t) →
      h.node i = none → t.node i = some {prototype := some listProto} →
      (IteratorTrace.data t).sequences.lookup i = some (stream xs) →
      Prepared h (.array xs) i t
  | derived : IteratorLazy.Declared h (fields c) cls t →
      IteratorLazy.Created t cls none i u → Initialized u i b v →
      IteratorClosure.initializeField v i (fields c) = some w →
      Prepared h (.custom b c) i w

theorem prepared {h s i w} (ok : setup h s = some (i,w)) : Prepared h s i w := by
  cases s with
  | array xs =>
    rw [setup] at ok
    cases e : create h listProto (stream xs) with
    | mk x t =>
      rw [e] at ok
      cases x with
      | object j =>
        cases ok
        obtain ⟨k,eq,unused,node,rest⟩ := IteratorStream.created e
        cases eq
        exact .dense e unused node rest
      | _ => cases ok
  | custom b c =>
    rw [setup] at ok
    obtain ⟨⟨cls,t⟩,decl,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨j,u⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨v,first,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨z,second,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .derived (IteratorLazy.declared decl) (IteratorLazy.created made)
      (initialized first) second

end JsProof.Test262.IteratorQuota
