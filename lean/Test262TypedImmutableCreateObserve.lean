import Test262TypedImmutableCreateRun

/-!
transferToImmutable with a numeric constructor argument allocates
a fresh zero-filled block. The candidate is both long enough and
live. Standard length validation would succeed. The proposed write
check can only stop at validation with the original TypeError heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open TypedArrays.Immutable.Machine (Pending Reaches pause)
open TypedArrays.Static (Ops Context Route Frame)
open TypedArrays.Species (number)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)

open TypedImmutableGate (initial full slots length)
open TypedArrays.Immutable (Fresh transfer transferred)

def start (e : Element) := initial e 2 DataViews.zeros
def destination (e : Element) := transfer (start e) (full e 2 0) (full e 2 1)

theorem supply (e : Element) :
    Transferred (start e) (destination e) (full e 2 0) (full e 2 1) 2 :=
  transferred ⟨rfl,rfl,show (0:Nat) ≠ 2 by decide,rfl,length ..,length ..,rfl,rfl,rfl,rfl,rfl⟩

def Event.word : Event → Option Text
  | .iterator => some (ascii "get source[Symbol.iterator]")
  | .length => some (ascii "get source.length")
  | .opened => some (ascii "call source[Symbol.iterator]")
  | .capture => some (ascii "get source iterator.next")
  | .next m => some (ascii "source iterator " ++ m)
  | .done b => some (ascii (if b then "get iterationResult.done true" else "get iterationResult.done false"))
  | .value x => some (ascii "get iterationResult.value " ++ x)
  | .construct xs =>
    if xs = arguments 1 then some (ascii "construct(1)")
    else if xs = arguments 2 then some (ascii "construct(2)") else none
  | .unexpected => none

def words : List Event → Option Column
  | [] => some []
  | x::xs => do return .text (← x.word)::(← words xs)

def logOf (p : Pending State) := words p.heap.extra.events

structure Failed (e : Element) (d : IteratorData) (ctx : Context) (h : Memory)
    (pending : Pending State) (events : Column) : Prop where
  selected : Reaches ctx (operations d (destination e) e) h .start pending
  immutable : TypedArrays.Immutable.check (slots e 2) (destination e).load
    (destination e).locked .write pending.value = .denied .immutable
  live : TypedArrays.Static.validateResult (operations d (destination e) e)
    pending.heap pending.route.size pending.value = .normal (full e 2 1)
  terminal : ∀ t q, TypedArrays.Immutable.Machine.Ends ctx (operations d (destination e) e)
    (fun _ => (destination e).locked) h t q ↔
    t = pending.heap ∧ q = .stop .validate .typeError
  logged : logOf pending = some events

theorem failed {e : Element} {d : IteratorData} {ctx : Context} {h : Memory}
    {p : Pending State} {events : Column}
    (run : Reaches ctx (operations d (destination e) e) h .start p)
    (candidate : p.value = .object 3) (bound : p.route.size ≤ 2)
    (logged : logOf p = some events) : Failed e d ctx h p events := by
  have slot : TypedArrays.read (slots e 2) p.value = some (3,(full e 2 1).view) := by
    rw [candidate];rfl
  have frozen := supply e
  refine ⟨run,TypedArrays.Immutable.write_locked slot frozen.immutable _,
    TypedArrays.Static.successful.mpr ⟨?_,2,length ..,bound⟩,fun _ _ =>
      TypedArrays.Immutable.Machine.only run slot frozen.immutable,logged⟩
  rw [candidate]
  exact TypedArrays.accepted_iff.mpr
    ⟨3,_,_,rfl,rfl,frozen.extent,TypedImmutableGate.fits e _ 1,rfl⟩
end JsProof.Test262.TypedImmutableCreate
