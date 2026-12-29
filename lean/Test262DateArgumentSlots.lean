import Test262DateArgumentGetter
import ObjectDateCallNow

/-! Both poisoned accessors are present at the call sites.
Installing an own accessor on the Date leaves [[DateValue]] intact. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.DateArgumentBypass
open Objects Objects.Dates DateArgumentGetter
open DateArgument (Store)
open DateHintRealm (symbol)
open DateJSONRealm (realm)
open GeneratorMeta (key)

def stamp (n : Int) := prepared.push (DateRealm.plain realm) (some (.finite n))
def patch (w : Store) (i : ObjectId) (o : Object) : Store :=
  let u := attributes w
  let b := o.put (.symbol symbol) (.accessor (some (nextFn w)) none false false)
  {u with heap := u.heap.setNode i b}

def first (n : Int) := patch (stamp n) 22 DateArgument.plain
def poisonedBoth (n : Int) := patch (first n) 23 (DateRealm.plain realm)
def copy (n : Int) := (poisonedBoth n).push (DateRealm.plain realm) (some (.finite n))

def Bound (w : Store) : Prop :=
    IntrinsicOwn.Reads w.heap 12 (key "defineProperty") (.object 13) ∧
    IntrinsicOwn.Reads w.heap 10 (key "toPrimitive") (.symbol symbol)

def Prepared (n : Int) :=
    DateArgument.base.heap.node 22 = none ∧ prepared.heap.node 22 = some DateArgument.plain ∧
    DateRealm.Created realm prepared (.finite n) 23 (stamp n) ∧
    Bound (stamp n) ∧ Installed (stamp n) 22 (first n) ∧ Bound (first n) ∧
    Installed (first n) 23 (poisonedBoth n) ∧ (poisonedBoth n).heap.extra.events = []

theorem bound {w : Store}
    (definer : w.heap.node 12 = some (DateJSONRealm.put DateHintRealm.fn "defineProperty" 13))
    (symbols : w.heap.node 10 = some DateHintRealm.symbols) : Bound w :=
  ⟨IntrinsicOwn.HasSlot.read (show IntrinsicOwn.HasSlot w.heap 12 (key "defineProperty")
    (.data (.object 13) true false true) from ⟨_,definer,rfl⟩),
   IntrinsicOwn.HasSlot.read (show IntrinsicOwn.HasSlot w.heap 10 (key "toPrimitive")
    (.data (.symbol symbol) false false false) from ⟨_,symbols,rfl⟩)⟩

theorem fresh {w : Store} {i} {n : Int} (valid : (Epoch.finite n).Valid)
    (len : w.heap.nodes.length = i) (owner : w.heap.node 0 = some DateHintRealm.owner) :
    DateRealm.Created realm w (.finite n) i (w.push (DateRealm.plain realm) (some (.finite n))) := by
  subst i
  obtain ⟨miss,put,slot,pres⟩ := w.pushed (DateRealm.plain realm) (some (.finite n))
  exact ⟨rfl,IntrinsicOwn.HasSlot.read
    (show IntrinsicOwn.HasSlot w.heap 0 (key "prototype") (.data (.object 1) false false false) from
      ⟨_,owner,rfl⟩),miss,rfl,⟨put,slot,valid⟩,pres⟩

theorem preparedBoth {n : Int} (ok : (Epoch.finite n).Valid) : Prepared n :=
  ⟨rfl,rfl,fresh ok rfl rfl,bound rfl rfl,installed rfl,bound rfl rfl,installed rfl,rfl⟩

end JsProof.Test262.DateArgumentBypass
