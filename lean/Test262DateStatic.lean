import Test262DateNumeric

/-!
Date.UTC with two to seven finite integral arguments uses the same
normalized calendar computation as multi-argument construction on a UTC
host. Only the constructor allocates. Check both paths in one realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateStatic
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table)
open TemporalBuiltin (ValueSlot)
open IntrinsicOwn (Reads HasSlot)

structure Ready (r : Table) (utc : ObjectId) (w : World S) : Prop where
  table : DateTable.Ready r w
  slot : ValueSlot w.heap r.realm.ctor "UTC" utc
  callable : r.realm.calls utc = true

variable {S : Type} {r : Table} {utc i : ObjectId} {w t : World S}

theorem Ready.preserved (pre : Ready r utc w) (ext : w.extendsHeap t) : Ready r utc t :=
  ⟨pre.table.preserved ext,DateRealm.keeps ext pre.slot,pre.callable⟩

theorem Ready.frame (pre : Ready r utc w) (same : t.heap = w.heap)
    (post : DateTable.Ready r t) : Ready r utc t :=
  ⟨post,by rw [same]; exact pre.slot,pre.callable⟩

structure Called (r : Table) (utc : ObjectId) (w : World S) (p : Parts) (e : Epoch) : Prop where
  get : Reads w.heap r.realm.ctor (key "UTC") (.object utc)
  fn : r.realm.calls utc = true
  computation : Construct (.fields p) e

theorem called (pre : Ready r utc w) {p e} (ok : Dates.Input.eval (.fields p) = some e) :
    Called r utc w p e :=
  ⟨HasSlot.read pre.slot,pre.callable,(construct ok).1⟩

namespace Example
open DateTable.Example (methods entry)

def ctor : Object :=
  let base := ({prototype := some 3} : Object).put (key "prototype") (.data (.object 1) false false false)
  base.put (key "UTC") (.data (.object 43) true false true)

def table : Table :=
  let r := DateTable.Example.table
  {r with realm := {r.realm with calls := fun i => r.realm.calls i || i == 43}}

def world (s : S) : World S :=
  ⟨⟨[ctor,methods,{prototype := some 3},DateRealm.Example.box "call" 4,{},
    DateRealm.Example.box "constructor" 6,{}, {},{}] ++
      List.replicate 35 {prototype := some 3},s⟩,fun _ => none⟩

theorem ready (s : S) : Ready table 43 (world s) := by
  refine ⟨⟨⟨⟨ctor,rfl,?_⟩,⟨methods,rfl,entry .getTime rfl⟩,⟨{prototype := some 3},rfl,rfl,rfl⟩,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,
    rfl,rfl,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    rfl,fun m h => ⟨methods,rfl,entry m h⟩,?_⟩,⟨ctor,rfl,Object.own_put _ _ _⟩,rfl⟩
  · unfold ctor
    rw [Object.own_put_other _ (by decide : key "prototype" ≠ key "UTC")]
    exact Object.own_put _ _ _
  · intro m listed
    change (DateTable.Example.table.realm.calls (DateTable.Example.function m) ||
      DateTable.Example.function m == 43) = true
    rw [DateTable.Example.call m listed]
    rfl

end Example

end JsProof.Test262.DateStatic
