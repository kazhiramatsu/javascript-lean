import FlowTypedIterCoreTrace

/-! Create a fresh array and its symbol iterator before the target.
Keep both allocated iterators live for the identity comparison. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedIterCoreComposition
open TypedIterCore
open TypedArrayIndex (Snapshot)
open IteratorIndexed (initial install base layout)
open StringScripts (World proto getter)
open TypedArrayFamily (Factory)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Iter (Row)
open Flow.Linear (Code effect fetch)
open DataViewFlow (Trace)
variable {p : TypedIterCore.Program} {k : IterKind} {a : Snapshot}
  {e : Element} {f : Factory}

def parentOf (id : Objects.ObjectId) : Code World Objects.ObjectId :=
  .action (fun h => IteratorIndexed.parent h id) "unavailable prototype"

def arrayIterator : Code World Objects.ObjectId :=
  .read fun h => fetch (IteratorIndexed.array h []) fun cell =>
    .write cell.2 <| .read fun t =>
    fetch (IteratorIndexed.invoke t false cell.1 .symbol) fun it =>
    .write it.active.heap (parentOf it.id)

theorem parentOf_iff {i j : Objects.ObjectId} {h t : World} :
    Trace (parentOf i) h j t ↔ IteratorIndexed.parent h i = some (j,t) := by
  rw [Trace,Flow.Linear.trace_iff,parentOf,Flow.Linear.action]

theorem array_effect (h : World) :
    effect arrayIterator h = IteratorIndexed.reference h := by
  rw [arrayIterator,effect,Flow.Linear.lookup,IteratorIndexed.reference,IteratorIndexed.empty]
  cases IteratorIndexed.array h [] with
  | none => rfl
  | some x =>
    cases x with
    | mk i t =>
      dsimp only [Option.bind,bind,Bind.bind]
      rw [effect,effect,Flow.Linear.lookup]
      cases IteratorIndexed.invoke t false i .symbol with
      | none => rfl
      | some z =>
        exact Flow.Linear.action (fun u => IteratorIndexed.parent u z.id)
          "unavailable prototype" z.active.heap

def allocate (k : IterKind) : Code World IteratorIndexed.State :=
  .read fun h =>
    let (id,t) := h.allocate {}
    .write t <| .read fun u =>
      let it := install u id k
      .write it.active.heap (.done it)

theorem allocated (h : World) (k : IterKind) :
    Trace (allocate k) h (start h k) (start h k).active.heap :=
  Flow.Linear.trace_iff.mpr rfl

def Related (k : IterKind) :=
  let h := refState.active.heap
  let s := start h k
  Trace arrayIterator initial base.owner h ∧
  Trace (allocate k) h s s.active.heap ∧
  h.node s.src = none ∧
  s.active.heap.node refState.id = some (proto base.owner) ∧
  s.active.heap.node s.id = some (proto base.owner) ∧
  s.id ≠ refState.id ∧ Trace (parentOf s.id) s.active.heap base.owner s.active.heap

theorem related_iff : Related k ↔ SameParent k := by
  constructor
  · rintro ⟨r,_,h,x,y,n,back⟩
    rw [Trace,Flow.Linear.trace_iff,array_effect] at r
    exact ⟨r,h,x,y,n,parentOf_iff.mp back⟩
  · rintro ⟨r,h,x,y,n,back⟩
    refine ⟨?_,allocated _ _,h,x,y,n,parentOf_iff.mpr back⟩
    rw [Trace,Flow.Linear.trace_iff,array_effect]
    exact r

end JsProof.Test262.TypedIterCoreComposition
