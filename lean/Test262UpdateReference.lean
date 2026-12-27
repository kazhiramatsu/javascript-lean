import Test262UpdateConversion
import ObjectRules

/-!
A fresh Script var is a mutable data cell. A this-qualified access to
that same own global property addresses the same cell. Nested references
pass only through mutable own data slots. Dense array elements already
exist, so their writes cannot extend the array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Update
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Update (Operation Direction Position Actions)
open ObjectBox (World State Brand lookup put)


inductive Ref where
  | cell (x : String)
  | field (owner : ObjectId) (name : Key)
  deriving Repr, Lean.ToExpr

def ownData (h : World) (i : ObjectId) (k : Key) : Option V := do
  let .data v true true true ← (← h.node i).own k | none
  return v

def follow (h : World) (ref : Ref) : List Key → Option Ref
  | [] => some ref
  | k::ks => do
    let v ← match ref with
      | .cell x => ObjectBox.lookup h x
      | .field i f => ownData h i f
    let .object owner := v | none
    follow h (.field owner k) ks

def target (h : World) (t : Target) : Option Ref := do
  guard (ObjectBox.lookup h t.binding).isSome
  follow h (.cell t.binding) t.path

def load (h : World) : Ref → Option V
  | .cell x => ObjectBox.lookup h x
  | .field i k => ownData h i k

def noCalls : Calls State := fun _ _ _ h => (.typeError,h)

def writable (h : World) (i : ObjectId) (k : Key) (o : Object) : Bool :=
  match o.own k with
  | none => o.prototype == some Brand.ordinary.prototype && i >= 24
  | some _ => (ownData h i k).isSome

def fieldWrite (h : World) (i : ObjectId) (k : Key) (v : V) :
    Option (Outcome State Unit) := do
  let o ← h.node i
  guard (writable h i k o)
  let (.normal true,next) ← Objects.set noCalls h i k v (.object i) h.nodes.length | none
  return (.normal (),next)

def save (h : World) (ref : Ref) (v : V) : Option (Outcome State Unit) :=
  match ref with
  | .cell x => Compound.write h x v
  | .field i k => fieldWrite h i k v

def actions (lhs : Target) : Actions State Ref Ref where
  resolve h := do return (.normal (← target h lhs),h)
  read h ref := do return (.normal (ref,← load h ref),h)
  arithmetic := arithmetic representative
  sum := Compound.ArithmeticNumber.sum
  write := save

theorem owner {h : World} {i : ObjectId} {k : Key} {v : V}
    (ok : ownData h i k = some v) :
    Search h i k 1 (some ⟨i,.data v true true true⟩) := by
  unfold ownData at ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨d,prop,ok⟩ := unpack ok
  cases d with
  | accessor => cases ok
  | data w a b c =>
    cases a <;> cases b <;> cases c <;> cases ok
    exact .own node prop

theorem read_slot {h : World} {i : ObjectId} {k : Key} {v : V}
    (ok : ownData h i k = some v) (calls : Calls State) :
    Get calls h i k (.object i) 1 (.normal v,h) := by
  apply get_iff.mpr
  rw [Objects.get,(owner ok).run]
  rfl

theorem write_slot {h u : World} {i : ObjectId} {k : Key} {v : V}
    (ok : fieldWrite h i k v = some (.normal (),u)) :
    Objects.Set noCalls h i k v (.object i) h.nodes.length (.normal true,u) := by
  unfold fieldWrite at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨result,_⟩,hit,ok⟩ := unpack ok
  cases result with
  | normal r =>
    cases r <;> cases ok
    exact set_iff.mpr hit
  | _ => cases ok
end JsProof.Test262.Update
