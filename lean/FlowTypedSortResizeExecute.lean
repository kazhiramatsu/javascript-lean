import FlowTypedSortResizeCall
import FlowLinearAsk

/-! Executable sort on the logical view. Its key table is justified
by the separately checked comparison schedules. Keep the concrete
return values from the key sort as the writeback arguments. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortResizeComposition
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Number Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open TypedSortResize
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V} {how : TypedSortResize.Order} {c : Context}
  {xs ys : List Nat} {caught twice : Bool}
open IteratorResizeEdit (Memory memory)
open Flow.Linear (ask ask_iff require_iff)
open Objects.TypedArrays.NatSort (scalar key unpack)
open Objects.Assign (indexKey)

def writeBack (r : Region) (e : Element) : Nat → List V → Code Memory Unit
  | _,[] => .done ()
  | i,x::xs =>
    (ResizeAccess.put r (format e).big owner (indexKey i) x).bind fun
    | .normal () => writeBack r e (i+1) xs
    | _ => .blocked "writeback must succeed"

theorem writes (run : Stored r e le i xs s b t d) :
    Runs machine (writeBack r e i (xs.map (scalar (format e).big))) (memory s) () (memory t) := by
  induction xs generalizing i s b with
  | nil =>
    obtain ⟨rfl,_⟩ := run
    exact .done
  | cons x xs ih =>
    obtain ⟨same,u,_,one,rest⟩ := run
    rw [List.map_cons,writeBack,← same]
    exact Runs.bind_iff.mpr ⟨.normal (),memory u,Flow.VM.execution_iff.mp one.2.1,ih rest⟩

def executeSort (c : Context) (r : Region) (e : Element) (how : TypedSortResize.Order)
    (caught : Bool) : Code Memory Unit :=
  insist (how.enabled c) <| .read fun h =>
    match r.length h.extra.size with
    | none => insist caught (.done ())
    | some n => insist (!caught) <|
      (collect (logical r e) 0 n).bind fun values =>
      ask (Flow.SortSchedule.arrange (key how.grade) values) (writeBack r e 0)

theorem executes_sort (image : Image e le s b) (call : Called c r s e le b how caught t d) :
    Runs machine (executeSort c r e how caught) (memory s) () (memory t) := by
  obtain ⟨allowed,_,sorted⟩ := call
  rw [executeSort,allowed,Flow.Linear.insist,ite_eq_left (rfl : true = true),Runs.read_iff,
    show (memory s).extra = s from rfl]
  cases caught with
  | true =>
    obtain ⟨fail,rfl,rfl⟩ := sorted
    have invalid := ResizeAccess.enter_iff.mp fail
    cases length : r.length t.size with
    | none => exact .done
    | some n =>
      rw [(TypedRABBatch.validated image length).1] at invalid
      cases invalid
  | false =>
    obtain ⟨_,xs,ys,view,got,order,stored,_⟩ := sorted
    have length := (IteratorResize.measured image).symm.trans (width_iff.mp view)
    rw [length]
    have arrange := order.2.2.1
    rw [TypedChangeComposition.Ordered,unpack,unpack] at arrange
    exact Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp got.2,
      ask_iff.mpr ⟨_,arrange,writes stored⟩⟩

end JsProof.Test262.TypedSortResizeComposition
