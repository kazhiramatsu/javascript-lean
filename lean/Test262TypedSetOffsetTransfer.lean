import Test262TypedSetOffsetCoerce
import Test262TypedSetTablesEntry

/-!
Replay a typed source transfer with the real argument instead of a
pre-truncated integer. Conversion is a source-local heap computation.
The offset objects cannot read or modify either buffer. Their call
history is retained separately from the byte heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedArrays.Transfer (Context End Ops Runs rawOps rawCopy remote)
open TypedSetStore (Concrete Representative image)
open DataViews (Bytes)
open TypedSetTables (Entry Source)
open TypedSetCopy (Pair slots load)
open TypedArrays.Transfer (Copied raw_step typed_success)

def Arg.ops (x : Arg) (a b : Witness) : Ops Bytes :=
  {rawOps (slots a b) (load a b) with
    toNumber := fun h v => do
      let (.normal d,_) ← x.hooks.numberOf (x.heap {}) v | none
      return (.normal d,h)}

def Actual (x : Arg) (a b : Witness) (i : Nat) (h t : Bytes) : Prop :=
  (∃ d, x.hooks.numberOf (x.heap {}) x.value = some (.normal d,x.heap {} x.calls) ∧
    ArraySearch.truncate d = .natural i) ∧
  Runs (remote a b x.value) (x.ops a b) ⟨[],h⟩ .start ⟨.result,.normal,⟨[],t⟩⟩

theorem same_copy {a b : Witness} {k n i : Nat} {h t : Bytes} {x : Arg}
    (views : Pair a b k n) (moved : Copied a b i k n h t)
    (ok : x.index = some i) : Actual x a b i h t := by
  obtain ⟨d,normal,step⟩ := integer ok
  have converted := converted_number normal {}
  refine ⟨⟨_,converted,step⟩,?_⟩
  have done : t = rawCopy a b i h := moved.transfer.exact
  rw [done]
  refine typed_success (ctx:=remote a b x.value) (ops:=x.ops a b) (t:=⟨[],h⟩)
    views.target.object ?_ step views.target.inspect views.source.object views.source.inspect
    ?_ ?_ (raw_step views.source views.target moved.same ⟨[],h⟩)
  · change (do
      let (.normal d,_) ← x.hooks.numberOf (x.heap {}) x.value | none
      return (Objects.Completion.normal d,(⟨[],h⟩ : Heap Bytes))) = _
    rw [converted]
    rfl
  · exact (Nat.add_comm i k) ▸ moved.room
  · exact congrArg TypedArrays.Species.big moved.same

theorem transfer {r : Entry} {e : Element} {f : Factory} {le : Bool}
    {xs : Column} {x : Arg} {src dst last : Bytes}
    (done : TypedSetTables.Completed (.fixed .factory .selected xs) r e f le src dst last)
    (ok : x.index = some r.offset) :
    let s := Source.fixed .factory .selected xs
    Actual x (r.source s e f) (r.target e f) r.offset (s.pair src dst) last := by
  intro s
  cases done.run with
  | bits exactCopy => exact same_copy done.initial.geometry exactCopy.exact ok
  | numeric different _ _ => exact False.elim (different rfl)
end JsProof.Test262.TypedSetOffset
