import FlowResizeSetSourceCursor
import FlowResizeSetSourceDense

/-! Consume the exact published value and perform the two edits of
the single-item push. The append index is supplied by the loop, and
the VM builds the array contents starting from any matching pre. -/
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
open Objects.Iteration
open Objects.IteratorResult (Created)
open IteratorResize (Level HeapState layout Answer)
open GeneratorMeta (V)
variable {c : Level} {out : Answer} {v : V} {z : Int} {prior : HeapState}

def convert (v : V) := fetch (W:=Unit) (BigIntConversion.invoke v) .done

theorem convert_iff :
    Trace (convert v) () (.value z) () ↔ BigIntConversion.Called v (.value z) := by
  rw [convert,Trace,Flow.Linear.Query.trace,Flow.Linear.Query.read,BigIntConversion.called_iff]

def append (i : Nat) (x : Values.Datum) : Code (Column × Nat) Unit :=
  require ((Objects.ArrayEnds.insert 0 i i [.primitive x]).script =
    [.put 0 i (.primitive x),.resize 0 (i+1)]) <| .read fun p =>
    require (p.2 = i) <| .write (p.1 ++ [x],p.2) <|
    .read fun q => .write (q.1,i+1) (.done ())

theorem append_iff {x : Values.Datum} :
    (∀ pre : Column, Trace (append i x) (pre,i) () (pre ++ [x],i+1)) ↔
      TypedRABSetSource.Push i x := by
  constructor
  · intro ok
    exact (require_iff.mp (Flow.VM.execution_iff.mp (ok []))).1
  intro checks p
  rw [Trace,Flow.VM.execution_iff,append,require_iff]
  refine ⟨checks,?_⟩
  rw [Flow.Linear.runs_iff,Flow.Linear.effect,Flow.Linear.require_eq]
  dsimp only
  unfold guard
  rw [ite_eq_left rfl]
  rfl

def Done (r : Region) (e : Element) (le : Bool) (b : Block) (c : Level) :=
  let a := Indexed.finish layout (Indexed.stopped c)
  Trace (next r e le b) c (.normal a.1) a.2

def Delivery (r : Region) (e : Element) (le : Bool) (b : Block) (c : Level) (v : V) :=
  let a := Indexed.emit layout (Indexed.advance c c.cursor.index) v false
  Trace (next r e le b) c (.normal a.1) a.2

inductive Loop (r : Region) (e : Element) (le : Bool) (b : Block) :
    Level → Nat → Column → Prop where
  | stop {c : Level} {i : Nat} : Done r e le b c → Loop r e le b c i []
  | item {c : Level} {v : V} {z : Int} {i : Nat} {vs : Column} : Delivery r e le b c v → Trace (convert v) () (.value z) () →
      (∀ p : Column, Trace (append i (.big z)) (p,i) () (p ++ [Values.Datum.big z],i+1)) →
      Loop r e le b (Indexed.emit layout (Indexed.advance c c.cursor.index) v false).2
        (i+1) vs → Loop r e le b c i (.big z :: vs)

theorem iterated (ran : Loop r e le b c i vs) :
    TypedRABSetSource.Iterated r e le b c i vs := by
  induction ran with
  | @stop c i done =>
      exact .exhausted ((next_iff (out:=Indexed.finish layout (Indexed.stopped c))).mp
        (Flow.VM.execution_iff.mp done))
  | @item c v z i _ read converted pushed _ ih =>
      let pos := Indexed.advance c c.cursor.index
      exact .next ((next_iff (out:=Indexed.emit layout pos v false)).mp
          (Flow.VM.execution_iff.mp read))
        (Indexed.emitted layout pos v false).2 (convert_iff.mp converted)
        (append_iff.mp pushed) ih

theorem loop_iff (kind : c.cursor.kind = .value) :
    Loop r e le b c i vs ↔ TypedRABSetSource.Iterated r e le b c i vs := by
  refine ⟨iterated,?_⟩
  intro ran
  induction ran with
  | exhausted got =>
      exact .stop (Flow.VM.execution_iff.mpr (next_iff.mpr got))
  | @next c out prior v z i _ got seen cast pushed _ ih =>
      have step := next_iff.mpr got
      have eq := exact_value (out:=out) kind step seen
      subst out
      exact .item (Flow.VM.execution_iff.mpr step) (convert_iff.mpr cast)
        (append_iff.mpr pushed) (ih kind)

end JsProof.Test262.ResizeSetSource
