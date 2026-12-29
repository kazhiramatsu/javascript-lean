import Test262DateNumeric

/-! The Date table extended with an inherited Function.prototype.apply.
The call and apply properties have distinct function identities. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DateSetGrid
open Objects Objects.Dates
open GeneratorMeta (key)
open DateTable.Example (methods entry function)

def table : DateTable.Table :=
  let t := DateTable.Example.table
  {t with realm := {t.realm with calls := fun i => t.realm.calls i || i == 43}}

def functions := (DateRealm.Example.box "call" 4).put (key "apply")
  (.data (.object 43) true false true)

def start : World Unit :=
  ⟨⟨[TemporalBuiltin.Example.owner 1,methods,{prototype := some 3},functions,{},
    DateRealm.Example.box "constructor" 6,{}, {},{}] ++
      List.replicate 35 {prototype := some 3},()⟩,fun _ => none⟩

structure Available (m : Method) (w : World Unit) : Prop where
  ready : DateTable.Ready table w
  apply : w.heap.node (table.fn m) = some {prototype := some 3}
  owner : w.heap.node 3 = some functions

variable {m : Method} {w t : World Unit} {i : ObjectId} {e : Epoch}

theorem available (enabled : m.setter = true) : Available m start := by
  refine ⟨⟨⟨⟨TemporalBuiltin.Example.owner 1,rfl,Object.own_put _ _ _⟩,
    ⟨methods,rfl,entry .getTime rfl⟩,⟨{prototype := some 3},rfl,rfl,rfl⟩,
    ⟨functions,rfl,?_⟩,rfl,rfl,rfl,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    rfl,fun m h => ⟨methods,rfl,entry m h⟩,?_⟩,?_,rfl⟩
  · unfold functions
    rw [Object.own_put_other _ (by decide : key "call" ≠ key "apply")]
    exact Object.own_put _ _ _
  · intro fn listed
    change (DateTable.Example.table.realm.calls (function fn) || function fn == 43) = true
    rw [DateTable.Example.call fn listed]; rfl
  · cases m with
    | set b f => cases b <;> cases f <;> rfl
    | setTime => rfl
    | _ => cases enabled

theorem Available.kept (a : Available m w) (keep : w.extendsHeap t) :
    Available m t :=
  ⟨a.ready.preserved keep,(keep.2 _ _ a.apply).1,(keep.2 _ _ a.owner).1⟩

theorem Available.written (a : Available m w) (live : DateRealm.Holds table.realm w i e) :
    Available m (w.put i .invalid) :=
  ⟨a.ready.put (DateTable.Holds.distinct a.ready live) .invalid,a.apply,a.owner⟩

theorem Available.loaded (a : Available m w) :
    table.realm.calls 43 = true ∧ ∀ call,
      Get call w.heap (table.fn m) (key "apply") (.object (table.fn m)) 2
        (.normal (.object 43),w.heap) :=
  ⟨rfl,fun _ => ⟨_,Search.parent a.apply rfl rfl
    (.own a.owner (Object.own_put _ _ _)),.data⟩⟩

end JsProof.Test262.DateSetGrid
