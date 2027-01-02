import FlowLinearQueryChecks
import FlowTypedSortResizeSeed
import FlowTypedSortResizeComparator
import FlowTypedSortResizeWrite
import FlowTypedRABGate
import Test262TypedSortResizeSort

/-! Resolve the method and check the callback before witnessing the
current buffer. Invalid views stop there. A valid view requires all
allowed comparison schedules and the entire writeback trace. -/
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

open TypedArrayStates (Layout)
open TypedArrayBrands (resolve comparatorOK)
open ResizeAccess (enter enter_iff)

def callable (e : Element) (r : Region) (b : Block) (how : TypedSortResize.Order) :
    Code Unit Unit :=
  let h := Layout.store ⟨e,r.offset*e.bytes,r.count⟩ (.live b.size)
  match args how with
  | [] | .primitive .undef :: _ => .done ()
  | arg :: _ => insist (h.callable arg) (.done ())

def Method (e : Element) (r : Region) (b : Block) (how : TypedSortResize.Order) :=
  resolve .prototype "sort" = some method ∧ method.route = .comparator ∧
    Trace (callable e r b how) () () () ∧ ResizeAccess.Method e "sort" method.id

theorem method_iff : Method e r b how ↔ Selected e r b how := by
  rw [Method,ResizeAccess.method_iff,Selected]
  dsimp only
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  cases how with
  | standard => exact ⟨fun _ => rfl,fun _ => .refl⟩
  | oddFirst =>
    rw [Trace,Flow.Linear.Query.trace,callable,args,Flow.Linear.Query.require_iff]
    exact and_iff_left rfl

def Sorted (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (how : TypedSortResize.Order) (caught : Bool) (t : Buffer) (d : Block) : Prop :=
  if caught then Trace (enter r e b) () .typeError () ∧ t = s ∧ d = b
  else Trace (enter r e b) () (.normal (r.record e b)) () ∧
    ∃ xs ys, Trace (width r e) b xs.length b ∧ Collected r s e le b 0 xs ∧
      Flow.GradedSort.Stable (format e).big how.grade xs ys (compare how (format e).big) ∧
      Stored r e le 0 ys s b t d ∧
      Trace (store r e 0 ys) (IteratorResizeEdit.memory s) () (IteratorResizeEdit.memory t)

theorem sorted_iff : Sorted r s e le b how caught t d ↔ Finish r s e le b how caught t d := by
  cases caught with
  | true =>
    constructor
    · rintro ⟨fail,rfl,rfl⟩; exact .invalid (enter_iff.mp fail)
    · intro finish
      cases finish with
      | invalid fail => exact ⟨enter_iff.mpr fail,rfl,rfl⟩
  | false =>
    constructor
    · rintro ⟨ok,xs,ys,len,got,order,stored,_⟩
      exact .normal (enter_iff.mp ok) (width_iff.mp len) (collected_iff.mp got)
        ((Flow.GradedSort.stable_iff (models _ _)).mp order) (stored_iff.mp stored)
    · intro finish
      cases finish with
      | normal ok len got order wrote =>
        have stored := stored_iff.mpr wrote
        exact ⟨enter_iff.mpr ok,_,_,width_iff.mpr len,collected_iff.mpr got,
          (Flow.GradedSort.stable_iff (models _ _)).mpr order,stored,stored_trace stored⟩

def Called (c : Context) (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (how : TypedSortResize.Order) (caught : Bool) (t : Buffer) (d : Block) :=
  how.enabled c = true ∧ Method e r b how ∧ Sorted r s e le b how caught t d

theorem called_iff : Called c r s e le b how caught t d ↔ Invoked c r s e le b how caught t d := by
  rw [Called,method_iff,sorted_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun q => ⟨q.declared,q.method,q.result⟩⟩

end JsProof.Test262.TypedSortResizeComposition
