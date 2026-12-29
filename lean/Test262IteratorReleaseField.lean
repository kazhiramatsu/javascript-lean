import Test262IteratorLazy

/-! A close method can store a boolean or increment a small
postfix counter. Both updates use ordinary Set. Counter increments
are confined to exactly representable values and a read of a
different kind or an out-of-domain value invalidates the trace. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRelease
open Objects Values
open GeneratorMeta (key guarded)
open IteratorTrace (Memory)
open IteratorPlan (staticRead static_get)
open IteratorClosure (Field closedKey on)
open IteratorLive (write written)
open ArrayCallback (indexValue)

inductive Finalizer where
  | absent
  | flag (f : Field) (echo : Bool)
  | count
  deriving Repr, Lean.ToExpr

def Finalizer.layout : Finalizer → Option Field
  | .absent => none
  | .flag f _ => some f
  | .count => some ⟨false,false⟩

def countKey := key "closeCount"

def fields (h : Memory) (i : ObjectId) : Finalizer → Option Memory
  | .absent => some h
  | .flag f _ => IteratorClosure.initializeField h i (some f)
  | .count => do
    let obj ← h.node i
    guard (obj.extensible && (obj.own countKey).isNone)
    return h.setNode i (obj.put countKey (.fresh (indexValue 0)))

def make (h : Memory) (cls : ObjectId) (f : Finalizer) : Option (ObjectId × Memory) := do
  let (i,t) ← IteratorLazy.create h cls none
  return (i,← fields t i f)

theorem made {h cls f i z} (ok : make h cls f = some (i,z)) :
    ∃ t, IteratorLazy.Created h cls none i t ∧ fields t i f = some z := by
  obtain ⟨⟨j,t⟩,instanceOf,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,init,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨t,IteratorLazy.created instanceOf,init⟩

def counter (h : Memory) (i : ObjectId) : Option Nat := do
  let v ← staticRead h i countKey
  if Properties.same v (indexValue 0) then return 0
  guard (Properties.same v (indexValue 1))
  return 1

theorem count_read {h i n} (ok : counter h i = some n) :
    n ≤ 1 ∧ Get IteratorTrace.call h i countKey (.object i) h.nodes.length
      (.normal (indexValue n),h) := by
  obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next zero =>
    cases rest
    rw [(Properties.same_iff _ _).mp zero] at read
    exact ⟨Nat.zero_le _,static_get read _⟩
  next =>
    obtain ⟨_,one,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    rw [(Properties.same_iff _ _).mp (guarded one)] at read
    exact ⟨Nat.le_refl _,static_get read _⟩

def update (h : Memory) (i : ObjectId) : Finalizer → Option Memory
  | .absent => none
  | .flag f _ => write h i closedKey (on f.write)
  | .count => do
    let n ← counter h i
    write h i countKey (indexValue (n+1))

theorem incremented {h i t} (ok : update h i .count = some t) :
    ∃ n, n ≤ 1 ∧
    Get IteratorTrace.call h i countKey (.object i) h.nodes.length (.normal (indexValue n),h) ∧
    Objects.Set IteratorTrace.call h i countKey (indexValue (n+1)) (.object i)
      h.nodes.length (.normal true,t) ∧
    (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
    (Number.ofNat (n+1)).finiteUnits = some (false,(n+1)*2^1074) := by
  rw [update] at ok
  obtain ⟨n,read,put⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨bound,get⟩ := count_read read
  exact ⟨n,bound,get,written put,Number.natural_exact (Nat.le_trans bound (by decide)),
    Number.natural_exact (Nat.le_trans (Nat.succ_le_succ bound) (by decide))⟩

end JsProof.Test262.IteratorRelease
