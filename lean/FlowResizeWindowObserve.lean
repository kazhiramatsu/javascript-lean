import FlowResizeWindowValues
import FlowTypedSetStoreHistory

/-! A current result is compared only after a successful capture and
creation. A failing slice stops at validation. A failed subarray
instead selects the constructor and reaches its range check. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeWindow
open IteratorResize (Buffer Image Region Name extent)
open IteratorRegrow (Views)
open TypedRABWindow (Query Output cut target request initial output sub)
open TypedRABCallback (home selected source)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span Method)
open Objects.Resizable (Block)
open Values (Datum)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le derived : Bool} {r : Region} {s t : Buffer}
  {b d : Block} {a : Span} {q : Query} {vs : Views} {m : Method}
open TypedRABWindow (Performed Rejected)

def Accepted (q : Query) (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block) :=
  let a := cut q r s
  let o := output r a e b q.method
  Trace (capture q r e b) initial (.normal a) initial ∧ Created r a e b q.method ∧
    Trace (compare le q.want) o () o

theorem accepted_iff : Accepted q r s e le b ↔ Performed q r s e le b :=
  ⟨fun ⟨start,make,seen⟩ =>
      ⟨capture_iff.mp start,created_iff.mp make,compare_iff.mp seen⟩,
    fun ok => ⟨capture_iff.mpr ok.prepared,created_iff.mpr ok.native,compare_iff.mpr ok.result⟩⟩

def Refused (q : Query) (r : Region) (s : Buffer) (e : Element) (b : Block) :=
  let a := cut q r s
  match q.method with
  | .slice => s.size < r.endPos ∧
    Trace (ResizeStable.validate (r.record e b)) () .typeError () ∧
    Trace (capture q r e b) initial .typeError initial
  | .subarray =>
    let u := sub r a
    Trace (capture q r e b) initial (.normal a) initial ∧
    (∀ derived, Picked derived) ∧ a.arguments (r.view e) .subarray = TypedRABWindow.arguments u e ∧
    ∃ why : Objects.TypedArrays.Region.Fault, why.error = Objects.DataViews.Error.rangeError ∧
      Trace (view u e b) () (.error why) ()

theorem refused_iff : Refused q r s e b ↔ Rejected q r s e b := by
  unfold Refused Rejected
  dsimp only
  cases q.method with
  | slice => exact and_congr Iff.rfl (and_congr ResizeStable.validate_iff capture_iff)
  | subarray =>
    constructor
    · rintro ⟨ran,pick,args,why,code,abort⟩
      exact ⟨capture_iff.mp ran,fun d => picked_iff.mp (pick d),args,why,code,view_iff.mp abort⟩
    · rintro ⟨ran,pick,args,why,code,abort⟩
      exact ⟨capture_iff.mpr ran,fun d => picked_iff.mpr (pick d),args,why,code,view_iff.mpr abort⟩

end JsProof.Test262.ResizeWindow
