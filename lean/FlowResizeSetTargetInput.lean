import FlowResizeSetTargetCursor
import FlowResizeSetSourceIterate

/-! Dense source arrays are passed directly to Number targets. For
a BigInt target, each step does length and element lookups at the
current index, advances the cursor, converts and pushes the value. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetTarget
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABSetTarget.Input (layout Level calls start)
open TypedRABSetTarget (numbers Packet)
open TypedRABSetSource (entries)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Species (big)
open ByteConversions (Column)
open Objects.Iteration
open Objects.IteratorResult (Created)
open ResizeSetSource (convert convert_iff append append_iff)
open GeneratorMeta (V)
variable {ys vs : Column} {c : Level} {e : Element} {xs : Packet}

def Size (c : Level) (n : Nat) :=
  TypedIntrinsic.Read calls c.heap 0 Objects.Assign.lengthKey 1
    (.normal (.primitive (.number (.ofNat n)))) c.heap

def Item (c : Level) (x : V) :=
  TypedIntrinsic.Read calls c.heap 0 (Objects.Assign.indexKey c.cursor.index) 1 (.normal x) c.heap

inductive Loop (ys : Column) : Level → Column → Prop where
  | stop {c : Level} : Size c ys.length →
      Trace (pull ys) c (Indexed.finish layout (Indexed.stopped c)).1
        (Indexed.finish layout (Indexed.stopped c)).2 → Loop ys c []
  | item {c : Level} {v : V} {z : Int} {out : Indexed.Answer Unit} {rest : Column} :
      Size c ys.length → Item c v → Trace (pull ys) c out.1 out.2 →
      Created c.heap layout.object v false out.1 out.2.heap →
      Trace (convert v) () (.value z) () →
      (∀ p : Column, Trace (append c.cursor.index (.big z)) (p,c.cursor.index) ()
        (p ++ [Values.Datum.big z],c.cursor.index+1)) →
      Loop ys out.2 rest → Loop ys c (.big z :: rest)

theorem loop_iff : Loop ys c vs ↔ TypedRABSetTarget.Input.Converted ys c vs := by
  constructor
  · intro h
    induction h with
    | @stop c size ran =>
      exact .done (TypedIntrinsic.trace_iff.mp size)
        ((pull_iff (out:=Indexed.finish layout (Indexed.stopped c))).mp ran)
    | @item c v z out rest size value ran made cast writes _ ih =>
      exact .more (TypedIntrinsic.trace_iff.mp size) (TypedIntrinsic.trace_iff.mp value)
        ((pull_iff (out:=out)).mp ran) made (convert_iff.mp cast) (append_iff.mp writes) ih
  · intro h
    induction h with
    | done size ran =>
      exact .stop (TypedIntrinsic.trace_iff.mpr size) (pull_iff.mpr ran)
    | more size value ran made cast writes _ ih =>
      exact .item (TypedIntrinsic.trace_iff.mpr size) (TypedIntrinsic.trace_iff.mpr value)
        (pull_iff.mpr ran) made (convert_iff.mpr cast) (append_iff.mpr writes) ih

def Prepared (e : Element) (xs : Packet) :=
  if big e then Loop (numbers xs) (start (numbers xs)) (entries e xs)
  else entries e xs = numbers xs

theorem prepared_iff : Prepared e xs ↔ TypedRABSetTarget.Prepared e xs := by
  rw [Prepared]
  constructor
  · cases k : big e with
    | true => exact fun ran => .iterated k (loop_iff.mp ran)
    | false => exact fun eq => .plain k eq
  · intro h
    cases h with
    | plain k eq => rw [k];exact eq
    | iterated k ran => rw [k];exact loop_iff.mpr ran

end JsProof.Test262.ResizeSetTarget
