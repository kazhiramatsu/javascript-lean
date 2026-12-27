import Test262PrivateGeneratorRead

/-!
A distinct heap identity is allocated for each private generator and
public accessor. Private slots live under (receiver, lexical owner, name).
An ordinary property stores the getter identity.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateGenerator
open Values Objects

structure Capture where
  owner : ObjectId
  label : String
  deriving Repr, DecidableEq

structure Table where
  methods : List (ObjectId × Capture) := []
  getters : List (ObjectId × Capture) := []
  deriving Repr

structure World where
  table : Table := {}
  heap : Store
  deriving Repr

def installMethod (owner : ObjectId) (w : World) (m : Method) : Option World := do
  let (fn,h) := w.heap.allocate {}
  let capture : Capture := ⟨owner,m.label⟩
  let (.normal (),after) := install h ⟨owner,owner,m.label⟩ (.method fn) | none
  let methods := (fn,capture) :: w.table.methods
  return ⟨{w.table with methods},after⟩

theorem installed_method {owner w m after} (ok : installMethod owner w m = some after) :
    ∃ fn, w.heap.node fn = none ∧
      findSlot w.heap ⟨owner,owner,m.label⟩ = none ∧
      findSlot after.heap ⟨owner,owner,m.label⟩ = some (.method fn) ∧
      lookup fn after.table.methods = some ⟨owner,m.label⟩ ∧
      (∀ addr, addr ≠ (⟨owner,owner,m.label⟩ : Address) →
        findSlot after.heap addr = findSlot w.heap addr) := by
  let fn := (w.heap.allocate {}).1
  let h := (w.heap.allocate {}).2
  let addr : Address := ⟨owner,owner,m.label⟩
  have same : findSlot h addr = findSlot w.heap addr := rfl
  rw [installMethod] at ok
  dsimp only at ok
  cases found : findSlot h addr with
  | some slot =>
    have bad : install h addr (.method fn) = (.typeError,h) := by rw [install,found]
    unfold fn h addr at bad
    rw [bad] at ok
    cases ok
  | none =>
    have add : install h addr (.method fn) = (.normal (),putSlot h addr (.method fn)) := by
      rw [install,found]
    unfold fn h addr at add
    rw [add] at ok
    cases ok
    refine ⟨fn,w.heap.allocate_fresh {},same.symm.trans found,find_put _ _ _,?_,?_⟩
    · change lookup fn ((fn,⟨owner,m.label⟩) :: w.table.methods) = _
      simp only [lookup,ite_true]
    · exact fun _ other => find_other h other (.method fn)

def installGetter (owner : ObjectId) (w : World) (g : Getter) : Option World := do
  let .method fn ← findSlot w.heap ⟨owner,owner,g.label⟩ | none
  let capture : Capture := ⟨owner,g.label⟩
  guard (lookup fn w.table.methods = some capture)
  let key ← nameKey g.name
  let o ← w.heap.node owner
  guard (o.extensible && (o.own key).isNone)
  let (id,next) := w.heap.allocate {}
  let updated := next.setNode owner (o.put key (.accessor (some id) none false true))
  let getters := (id,capture) :: w.table.getters
  return ⟨{w.table with getters},updated⟩

theorem installed_getter {owner w g after} (ok : installGetter owner w g = some after) :
    ∃ fn id key o updated,
      findSlot w.heap ⟨owner,owner,g.label⟩ = some (.method fn) ∧
      lookup fn w.table.methods = some ⟨owner,g.label⟩ ∧
      nameKey g.name = some key ∧ w.heap.node owner = some o ∧
      o.own key = none ∧ w.heap.node id = none ∧
      lookup id after.table.getters = some ⟨owner,g.label⟩ ∧
      after.heap.node owner = some updated ∧
      updated.own key = some (.accessor (some id) none false true) ∧
      after.heap.extra = w.heap.extra := by
  rw [installGetter] at ok
  obtain ⟨slot,hit,ok⟩ := Fields.splitBind ok
  cases slot with
  | field | getter | setter | accessor => cases ok
  | method fn =>
    change (do
      let capture : Capture := ⟨owner,g.label⟩
      guard (lookup fn w.table.methods = some capture)
      let key ← nameKey g.name
      let o ← w.heap.node owner
      guard (o.extensible && (o.own key).isNone)
      let (id,next) := w.heap.allocate {}
      let updated := next.setNode owner (o.put key (.accessor (some id) none false true))
      let getters := (id,capture) :: w.table.getters
      return World.mk {w.table with getters} updated) = some after at ok
    by_cases valid : lookup fn w.table.methods = some ⟨owner,g.label⟩
    · dsimp only at ok
      rw [valid] at ok
      obtain ⟨_,_,ok⟩ := Fields.splitBind ok
      obtain ⟨key,parsed,ok⟩ := Fields.splitBind ok
      obtain ⟨o,node,ok⟩ := Fields.splitBind ok
      cases empty : o.extensible && (o.own key).isNone with
      | false => rw [empty] at ok; cases ok
      | true =>
        rw [empty] at ok
        cases ok
        rw [Bool.and_eq_true] at empty
        have missing : o.own key = none := by
          cases e : o.own key with
          | none => rfl
          | some => rw [e] at empty; cases empty.2
        let id := (w.heap.allocate {}).1
        have before := Heap.allocate_preserves node {}
        refine ⟨fn,id,key,o,_,hit,valid,parsed,node,missing,w.heap.allocate_fresh {},
          ?_,Heap.node_setNode before _,o.own_put _ _,rfl⟩
        change lookup id ((id,⟨owner,g.label⟩) :: w.table.getters) = _
        simp only [lookup,ite_true]
    · dsimp only at ok
      obtain ⟨x,bad,_⟩ := Fields.splitBind ok
      change guard (lookup fn w.table.methods = some ⟨owner,g.label⟩) = some x at bad
      simp only [guard,ite_eq_right valid] at bad
      cases bad

def installAll (applyOne : World → α → Option World) (w : World) : List α → Option World
  | [] => some w
  | x :: xs => do
    let next ← applyOne w x
    installAll applyOne next xs

inductive InstalledAll (applyOne : World → α → Option World) :
    World → List α → World → Prop
  | done : InstalledAll applyOne w [] w
  | next : applyOne w x = some after → InstalledAll applyOne after xs final →
      InstalledAll applyOne w (x :: xs) final

theorem installed_all {applyOne : World → α → Option World} {w xs final}
    (ok : installAll applyOne w xs = some final) :
    InstalledAll applyOne w xs final := by
  induction xs generalizing w with
  | nil => cases ok; exact .done
  | cons x xs ih =>
    rw [installAll] at ok
    obtain ⟨_,hit,ok⟩ := Fields.splitBind ok
    exact .next hit (ih ok)
end JsProof.Test262.Classes.PrivateGenerator
