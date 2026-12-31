import Test262FunctionBodyConversion
import Test262FunctionEarlyEvalParameters
import ObjectIteratorIndexedDrain

/-! Project each immutable array of two strings onto its own indexed iterator.
Both spread sites traverse the full pair using independent iterators. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionParameterCuts
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open Iteration

def textValue (s : Text) : V := .primitive (.text s)
def items (a b : Text) := [textValue a,textValue b]
def layout : Indexed.Layout := ⟨0,1⟩
def ops : Indexed.Ops Unit := Indexed.plain layout

def arrayNode (a b : Text) : Object :=
  Arrays.build (some layout.array) 2 ((items a b).map some)

def source (a b : Text) : Indexed.World Unit :=
  Indexed.start ⟨[{},Arrays.build (some 0) 0 [],arrayNode a b],()⟩ 2 .value

def Finished (a b : Text) : Prop :=
  Arrays.literal (some layout.array) ((items a b).map some) = some (arrayNode a b) ∧
    ∃ t, Indexed.Collected ops (source a b) (items a b) t ∧ t.cursor.source = none

theorem picked {w : Indexed.World Unit} (a b : Text) (i n : Nat) (v : V)
    (present : w.heap.node 2 = some (arrayNode a b)) (height : w.heap.nodes.length = n+1)
    (within : i < 2) (item : Arrays.slot ((items a b).map some) i = some v) :
    ops.element w 2 i = some (v,w) := by
  have own := Arrays.build_slot (xs:=(items a b).map some) (some layout.array) 2
    (show 2 ≤ Arrays.maxLength from by decide)
    (Nat.lt_trans within (show 2 < Arrays.maxLength from by decide))
  rw [item] at own
  have path : Search w.heap 2 (Assign.indexKey i) (n+1) (some ⟨2,.fresh v⟩) :=
    .own present own
  have seen : Indexed.read w.heap 2 (Assign.indexKey i) = some v := by
    rw [Indexed.read,height,search_iff.mp path]
    rfl
  change (Indexed.read w.heap 2 (Assign.indexKey i)).map _ = _
  rw [seen]
  rfl

set_option exponentiation.threshold 4096 in
theorem finished (a b : Text) : Finished a b := by
  let w := source a b
  let x := (Indexed.emit layout (Indexed.advance w 0) (textValue a) false).2
  let y := (Indexed.emit layout (Indexed.advance x 1) (textValue b) false).2
  refine ⟨rfl,(Indexed.finish layout (Indexed.stopped y)).2,?_,rfl⟩
  refine .more (j:=3) (t:=x) ?_ rfl rfl ?_
  · refine .emit (a:=2) (len:=2) (u:=w) (t:=Indexed.advance w 0) (v:=textValue a)
      rfl rfl (by decide) (show 0 < 2 from by decide) (.value ?_)
    exact picked a b 0 2 (textValue a) rfl rfl (by decide) rfl
  refine .more (j:=4) (t:=y) ?_ rfl rfl ?_
  · refine .emit (a:=2) (len:=2) (u:=x) (t:=Indexed.advance x 1) (v:=textValue b)
      rfl rfl (by decide) (show 1 < 2 from by decide) (.value ?_)
    exact picked a b 1 3 (textValue b) rfl rfl (by decide) rfl
  refine .stop (j:=5) (Indexed.step_iff.mp ?_) ?_
  · rfl
  · rfl

end JsProof.Test262.FunctionParameterCuts
