import Test262IteratorProxyField
import Test262IteratorLazy

/-! Array entries pair one arrow with an independently supplied label.
The enclosing array is consumed by the indexed iterator rules. Each
iteration constructs its own receiver and allocates a fresh log. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyBatch
open Objects Values
open IteratorTrace (Memory arrayProto)
open GeneratorMeta (V guarded)
open IteratorResult (valueKey)

structure Entry where
  action : IteratorPlan.Apply
  label : Text
  deriving Repr, Lean.ToExpr

structure Program where
  initial : Nat
  limit : Nat
  entries : List Entry
  requests : Nat
  separator : Text
  front : Text
  back : Text
  deriving Repr, Lean.ToExpr

structure Pair where
  pair : ObjectId
  arrow : ObjectId
  item : Entry
  deriving Repr, Lean.ToExpr

def slots (fn : ObjectId) (name : Text) :=
  Arrays.literal (some arrayProto) [some (.object fn),some (.primitive (.text name))]

def pack (h : Memory) : List Entry → Option (List Pair × Memory)
  | [] => some ([],h)
  | e :: es => do
    let (fn,t) := h.allocate IteratorShape.ordinaryFunction
    let a ← slots fn e.label
    let (j,u) := t.allocate a
    let (ps,w) ← pack u es
    return (⟨j,fn,e⟩ :: ps,w)

inductive Packed : Memory → List Entry → List Pair → Memory → Prop where
  | done : Packed h [] [] h
  | more : h.allocate IteratorShape.ordinaryFunction = (fn,t) →
      slots fn e.label = some a → t.allocate a = (j,u) →
      Packed u es ps w → Packed h (e::es) (⟨j,fn,e⟩::ps) w

theorem packed {h entries pairs u} (ok : pack h entries = some (pairs,u)) :
    Packed h entries pairs u := by
  induction entries generalizing h pairs with
  | nil => cases ok; exact .done
  | cons e es ih =>
    rw [pack] at ok
    obtain ⟨a,boxed,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨ps,w⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .more rfl boxed rfl (ih ran)

def values (ps : List Pair) : List V := ps.map fun v => .object v.pair

def prepare (p : Program) : Option (ObjectId × List Pair × Memory) := do
  let (cls,h) ← IteratorLazy.declare IteratorInputs.start none
  let (ps,t) ← pack h p.entries
  return (cls,ps,← IteratorLazy.select t (values ps))

def Prepared (p : Program) (cls : ObjectId) (ps : List Pair) (t : Memory) :=
  ∃ h u, IteratorLazy.Declared IteratorInputs.start none cls h ∧
    Packed h p.entries ps u ∧ IteratorLazy.Selected u (values ps) t

theorem prepared {p cls ps t} (ok : prepare p = some (cls,ps,t)) : Prepared p cls ps t := by
  unfold prepare at ok
  obtain ⟨⟨_,_⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,keys,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨_,_,IteratorLazy.declared made,packed ran,IteratorLazy.selected keys⟩

def freshLog (h : Memory) := h.allocate (Arrays.build (some arrayProto) 0 [])

def source (h : Memory) (cls init : Nat) : Option (IteratorTrap.Graph × Memory) := do
  let (log,t) := freshLog h
  let (i,u) ← IteratorLazy.create t cls none
  let (.normal true,z) ← Proxies.ordinaryDefine .fresh valueKey
    (IteratorProxyField.num (.ofNat init)) u i | none
  return IteratorProxyMap.handler log i z

def Created (h : Memory) (cls init : Nat) (g : IteratorTrap.Graph) (w : Memory) :=
  ∃ log t i u z, freshLog h = (log,t) ∧ IteratorLazy.Created t cls none i u ∧
    Proxies.ordinaryDefine .fresh valueKey (IteratorProxyField.num (.ofNat init)) u i =
      some (.normal true,z) ∧ IteratorProxyMap.handler log i z = (g,w)

theorem created {h cls init g w} (ok : source h cls init = some (g,w)) : Created h cls init g w := by
  rw [source] at ok
  obtain ⟨⟨i,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,added,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    cases eq
    exact ⟨_,_,_,_,_,rfl,IteratorLazy.created made,added,Option.some.inj rest⟩
  · cases rest

end JsProof.Test262.IteratorProxyBatch
