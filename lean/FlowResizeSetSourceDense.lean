import FlowLinearQuery
import FlowResizeSetSourceNumbers
import Test262TypedRABSetSourceDense

/-! Array-like source. Keep own-index reads in the transfer VM,
and perform each conversion, encoding and byte store at its actual
destination address. The source array remains in the final heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetSource
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (cell pack unpackCells)
open TypedRABSetSource (Row entries dst initial buffer combine offset toIndex)
open ByteConversions (Column)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {fixed le : Bool} {r : Region} {s : Buffer} {b u : Block}
  {h t : Bytes} {a w : Witness} {i : Nat} {x : Option Nat} {xs ys : Row} {vs : Column}
open Objects (Heap)
open Objects
open TypedRABSetSource.Dense (state object slots context ops write)
open Flow.TypedTransfer (Execution Models Port standard standard_models execution_iff)
open TypedSetTablesComposition (Written written_iff)
open TypedArrayIndex (region converted)
open TypedArrayResize (format)
open Flow.Linear (effect)
open GeneratorMeta (V)

def put (w : Witness) (le : Bool) (addr j : Nat) (v : V) :
    Code (Heap Bytes) (Objects.Completion Unit) :=
  require (addr = w.id) <|
    match v with
    | .primitive y =>
      fetch ((format w.view.element).encode (converted w.view.element y)) fun bits =>
        .read fun g =>
        .write {g with extra:=(region w le j).write bits.1 g.extra} (.done (.normal ()))
    | _ => .blocked "expected primitive"

theorem put_eq (w : Witness) (le : Bool) (addr j : Nat) (v : V) (g : Heap Bytes) :
    effect (put w le addr j v) g = write w le g addr j v := by
  unfold put write
  rw [Flow.Linear.require_eq]
  apply Flow.Linear.continue_eq
  intro _
  cases v with
  | primitive y =>
    dsimp only
    cases (format w.view.element).encode (converted w.view.element y) <;> rfl
  | _ => rfl

def port (w : Witness) (le : Bool) : Port Bytes :=
  { standard (ops w le) with put := put w le }

theorem models (w : Witness) (le : Bool) : Models (port w le) (ops w le) :=
  let base := standard_models (ops w le)
  ⟨base.fire,base.number,base.box,put_eq w le,base.copy⟩

structure Packed (w : Witness) (le : Bool) (x : Option Nat) (vs : Column) (h t : Bytes) : Prop where
  literal : Trace (fetch (Arrays.literal none (slots vs)) .done) () (object vs) ()
  run : Execution (port w le) (context w x) (ops w le) (state vs h)
    .start ⟨.result,.normal,state vs t⟩
  filled : Written w le (toIndex x) vs h t

theorem packed_iff : Packed w le x vs h t ↔ TypedRABSetSource.Dense.Done w le x vs h t := by
  have literal : Trace (fetch (Arrays.literal none (slots vs)) .done) () (object vs) () ↔
      Arrays.literal none (slots vs) = some (object vs) := by
    rw [Trace,Flow.Linear.Query.trace,Flow.Linear.Query.read]
  exact ⟨fun p => ⟨literal.mp p.literal,(execution_iff (models w le)).mp p.run,
      written_iff.mp p.filled⟩,
    fun p => ⟨literal.mpr p.dense,(execution_iff (models w le)).mpr p.trace,
      written_iff.mpr p.writes⟩⟩

end JsProof.Test262.ResizeSetSource
