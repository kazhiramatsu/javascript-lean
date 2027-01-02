import FlowTypedRABAccess
import FlowTypedResizeMemory
import Test262TypedRABBatchWrites

/-! A cell write must agree in the logical and byte-addressed stores.
The byte trace also checks reading back every admitted encoding. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAccess
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open IteratorResizeEdit (Memory memory fromValue base)
open ForOf.Resize (scalar conversion load)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V}

open DataViewFlow (Trace)
open TypedResizeComposition (snapshot snapshot_iff)
open IteratorResizeCallback (live)

def read (r : Region) (e : Element) (le : Bool) (i : Nat) : Code Block V :=
  .read fun b => insist (live (r.record e b) i) <|
    .read fun t => .done (load e le (r.offset+i) t)

theorem read_iff :
    Trace (read r e le i) b v d ↔ concrete r e le b i = some v ∧ b = d := by
  rw [Trace,Flow.Linear.trace_iff,read,effect,concrete]
  cases live (r.record e b) i with
  | false => exact ⟨fun h => (nomatch h),fun h => (nomatch h.1)⟩
  | true =>
    change some (load e le (r.offset+i) b,b) = some (v,d) ↔
      some (load e le (r.offset+i) b) = some v ∧ b = d
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]

theorem get_iff {id : ObjectId} {k : Key} {h u : Memory} :
    Trace (get r big id k) h v u ↔ (base r big).get h id k = some (.normal v,u) := by
  rw [Trace,Flow.Linear.trace_iff,get_eq]
  change _ ↔ IteratorResizeEdit.pureResult h (IteratorResizeEdit.fetch r big h id k) =
    some (.normal v,u)
  cases IteratorResizeEdit.fetch r big h id k with
  | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | some got =>
    dsimp only [IteratorResizeEdit.pureResult,Option.map_some]
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq,Prod.mk.injEq]
    exact and_congr ⟨fun z => by cases z; rfl,fun z => by cases z; rfl⟩ Iff.rfl

def ReadAt (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block) (i x : Nat) :=
  Trace (read r e le i) b (.primitive (scalar e x)) b ∧
    Trace (get r (format e).big owner (indexKey i)) (memory s) (.primitive (scalar e x)) (memory s)

theorem read_at_iff : ReadAt r s e le b i x ↔ TypedRABBatch.ReadAt r s e le b i x := by
  rw [ReadAt,read_iff,get_iff]
  exact and_congr (and_iff_left rfl) Iff.rfl

def Written (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (i x : Nat) (t : Buffer) (d : Block) :=
  i < cells r s ∧
  Trace (put r (format e).big owner (indexKey i) (conversion e x)) (memory s) (.normal ()) (memory t) ∧
  TypedStorage.Cell (span e s.size) (format e) le (r.offset+i) (conversion e x)
    (.primitive (scalar e x)) b.data d.data ∧
  Trace (snapshot e le t d) () () () ∧ t.size = s.size

theorem written_iff : Written r s e le b i x t d ↔ TypedRABBatch.Written r s e le b i x t d := by
  rw [Written,snapshot_iff,TypedStorage.cell_iff,Trace,Flow.Linear.trace_iff,put_eq]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun q => ⟨q.valid,q.indexed,q.change,q.stored,q.size⟩⟩

end JsProof.Test262.ResizeAccess
