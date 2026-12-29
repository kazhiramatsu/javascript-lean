import Test262TypedImmutableSet

/-!
Contrasting an observation with the immutable-buffer proposal.
The alternative is a hypothesis restricted to the visible effect of
a numeric write. It returns true without a visible effect on a missing
index. It does not assert an ordering of V8's internal operations.
The ordinary proposal semantics, including its claims for every
unobserved continuation, are unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSetFirst
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayIndex (Classified Snapshot Valid)
open TypedArrayWrite (fromView fromHeap)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open Assign (indexKey)

open TypedImmutableSet
open TypedArrayWrite (Primitive Reaches State Layout position)
open TypedImmutableGate (full Prepared column Converted)

variable {S : Type} {locked : Protection} {c : Layout} {s : State S}
  {key : Key} {n : Number} {fuel id : Nat} {a : Snapshot}

def missingSucceeds (locked : Protection) (hook : Primitive S) (call : Calls S)
    (c : Layout) (s : State S) (fuel id : Nat) (key : Key) (v receiver : V) :
    Option (TypedArrayWrite.Outcome S Bool) :=
  if TypedArrayWrite.path c s key fuel id then do
    let .numeric n ← TypedArrayIndex.route key | none
    if (position (c.record s) n).isNone then return (.normal true,s)
    TypedImmutableIndex.send locked hook call c s fuel id key v receiver
  else none

theorem projection (path : Reaches c s key fuel id) (tag : Classified key (.numeric n))
    (yes : locked c.view.buffer = true) (hook : Primitive S) (call : Calls S) (v receiver : V) :
    missingSucceeds locked hook call c s fuel id key v receiver =
      some (.normal (position (c.record s) n).isNone,s) := by
  rw [missingSucceeds,path.run,tag.run]
  dsimp only [Bind.bind,Option.bind]
  cases (position (c.record s) n).isNone with
  | true => rfl
  | false => exact TypedImmutableIndex.blocked path tag yes hook call v receiver

theorem located {k : Code} (t : Target locked a) (same : Code.index n = k.hit) :
    position a.record n = k.hit := by
  cases h : k.hit with
  | some i => exact TypedArrayWrite.position_iff.mpr ((t.indices same).mpr h)
  | none =>
    apply TypedArrayWrite.invalid_iff.mpr
    intro i valid
    have seen := (t.indices same).mp valid
    rw [h] at seen; cases seen

def Answer (locked : Protection) (a : Snapshot) (log : Column) (r : Row)
    (start chain yes : Bool) : Prop :=
  let q := r.input
  let after := q.push log
  let s := fromHeap a (base after)
  Turn q.raw log q.code.key after ∧
  ∀ (hook : Primitive Column) (invoke : Calls Column),
    missingSucceeds locked hook invoke (fromView a) s 2 (Origin start)
      q.code.key (r.value.read a) (.object (Origin chain)) = some (.normal yes,s)

theorem answer (t : Target locked a) {r : Row} (ok : r.input.accept = true)
    (log : Column) (start chain : Bool) :
    Answer locked a log r start chain r.input.code.hit.isNone := by
  obtain ⟨_,tag,same,_⟩ := r.input.code.classified
  refine ⟨Input.key ok log,?_⟩
  intro hook invoke
  rw [projection (t.path start _ r.input) tag t.immutable]
  rw [← located t same]
  rfl

def outOfBounds : Row := ⟨.string .ten,.text [48]⟩

theorem out_of_bounds (t : Target locked a) :
    TypedArrayWrite.position a.record (.ofNat 10) = none ∧
    (∀ i, ¬ Valid a.record (.ofNat 10) i) ∧
    Classified outOfBounds.input.code.key (.numeric (.ofNat 10)) := by
  have tag : Classified outOfBounds.input.code.key (.numeric (.ofNat 10)) :=
    TypedArrayIndex.classified_iff.mp (by kernel_rfl)
  have none : TypedArrayWrite.position a.record (.ofNat 10) = none :=
    located (k:=Code.ten) t (by kernel_rfl)
  exact ⟨none,TypedArrayWrite.invalid_iff.mp none,tag⟩
end JsProof.Test262.TypedImmutableSetFirst
