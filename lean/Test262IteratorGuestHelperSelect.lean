import Test262IteratorGuestHelperRealm

/-! The method donor is a genuine guest helper created by calling a
method on a guest array iterator. The empty source is never advanced.
Read the selected method from the actual result of getPrototypeOf. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuestHelper
open Objects
open IteratorForeign (access Read read)
open IteratorRealms (Side globalRead GlobalRead global_read arrayId)
open IteratorGuest (Bound enter Enter entered arrays)
open IteratorTrace (Memory arrayProto valuesFn helperProto)
open GeneratorMeta (key guarded)
open Iteration.Helper (Request)
open IteratorRealmResult (output Output allocated)

def guest : Side := .guest

def empty (h : Memory) : Option (ObjectId × Memory) := do
  guard (globalRead h guest "Array" (guest.atId arrayId))
  guard (access h (guest.atId arrayId) (key "prototype") (.object (guest.atId arrayProto)))
  let (a,t) ← output h guest []
  guard (access t a (key "values") (.object (guest.atId valuesFn)))
  let (.object i,u) := IteratorStream.create t (guest.atId IteratorStream.listProto) [] | none
  return (i,u)

def Empty (h : Memory) (i : ObjectId) (u : Memory) :=
  GlobalRead h guest "Array" (guest.atId arrayId) ∧
  Read h (guest.atId arrayId) (key "prototype") (.object (guest.atId arrayProto)) ∧
  ∃ a t, Output h guest [] a t ∧ Read t a (key "values") (.object (guest.atId valuesFn)) ∧
    IteratorStream.create t (guest.atId IteratorStream.listProto) [] = (.object i,u) ∧
    t.node i = none ∧ u.node i = some {prototype := some (guest.atId IteratorStream.listProto)}

theorem emptied {h i u} (ok : empty h = some (i,u)) : Empty h i u := by
  obtain ⟨_,global,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,proto,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨a,t⟩,literal,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,got,more⟩ := Assign.bind_some_iff.mp more
  split at more
  next made =>
    cases more
    obtain ⟨_,same,unused,node,_⟩ := IteratorStream.created made
    cases same
    exact ⟨global_read (guarded global),read (guarded proto),a,t,allocated literal,
      read (guarded got),made,unused,node⟩
  · cases more

def fn (q : Request) := guest.atId (IteratorConsumer.function q)

def extract (h : Memory) (b : Bound) (q : Request) : Option Memory := do
  let (i,t) ← empty h
  let (j,u) ← enter arrays guest .direct b t i
  let (.normal (.object p),v) ← Lineage.direct u j | none
  guard (decide (p = guest.atId helperProto))
  guard (access v p (IteratorFrom.property q) (.object (fn q)))
  return v

def Extracted (h : Memory) (b : Bound) (q : Request) (u : Memory) :=
  ∃ i t j, Empty h i t ∧ Enter arrays guest .direct b t i j u ∧
    (∀ realm : Boxing.Realm IteratorTrace.Cell, Lineage.objectGet realm u (.object j) =
      some (.normal (.object (guest.atId helperProto)),u)) ∧
    Read u (guest.atId helperProto) (IteratorFrom.property q) (.object (fn q))

theorem extracted {h b q u} (ok : extract h b q = some u) : Extracted h b q u := by
  obtain ⟨⟨i,t⟩,a,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,s⟩,made,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨tag,w⟩,got,more⟩ := Assign.bind_some_iff.mp more
  cases tag with
  | normal v =>
    cases v with
    | object p =>
      obtain ⟨_,eq,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨_,accessed,e⟩ := Assign.bind_some_iff.mp more
      cases e
      have pEq := of_decide_eq_true (guarded eq)
      subst p
      obtain ⟨_,_,same⟩ := Lineage.direct_iff.mp got
      have sameHeap := congrArg Prod.snd same
      dsimp only at sameHeap
      subst s
      refine ⟨i,t,j,emptied a,entered made,?_,read (guarded accessed)⟩
      intro realm
      rw [Lineage.object_agrees]
      exact got
    | _ => cases more
  | _ => cases more

end JsProof.Test262.IteratorGuestHelper
