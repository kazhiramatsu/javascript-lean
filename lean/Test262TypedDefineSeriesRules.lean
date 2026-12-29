import Test262TypedDefineSeriesRun

/-! Lift each accepted command to its byte-store operation. A caught
TypeError retains the exact incoming block for the next assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.TypedDefineSeries
open Values Objects TypedViewPlan TypedViewWrite
open TypedArrays (Element)
open IteratorResize (Image Buffer)
open Resizable (Block)
open GeneratorMeta (unpack guarded)

variable {ctx : Context} {e : Element} {le : Bool} {s t : Buffer}
  {b : Block} {op : Command} {xs : List Command}

theorem advanced (image : Image e le s b) (ok : next ctx.layout s op = some t) :
    ∃ c, Step ctx e le s b op t c ∧ Image e le t c := by
  cases op with
  | change n =>
    rw [next] at ok
    split at ok
    next size =>
      cases ok
      obtain ⟨c,moved,post⟩ := image.change size
      exact ⟨c,.resize (resize_width size _) moved,post⟩
    next => cases ok
  | observe values =>
    rw [next] at ok
    split at ok
    next same =>
      cases ok
      have got := TypedViewObserve.observed .tracking image same
      exact ⟨b,.compare (TypedViewObserve.observed_alias got 4),image⟩
    next => cases ok
  | put x i v expected =>
    rw [next] at ok
    obtain ⟨r,found,more⟩ := unpack ok
    obtain ⟨_,bounds,rest⟩ := unpack more
    obtain ⟨index,value⟩ := Bool.and_eq_true_iff.mp (guarded bounds)
    have small : i < 10 := of_decide_eq_true index
    have arg := TypedViewEntries.input e i v ctx.many
    split at rest
    next live =>
      obtain ⟨_,check,last⟩ := unpack rest
      cases last
      have yes : expected = .normal := of_decide_eq_true (guarded check)
      cases yes
      obtain ⟨c,done,post,limit⟩ := TypedViewDefine.defined x image small live (of_decide_eq_true value)
      exact ⟨c,.write found (TypedViewKey.key small) arg done limit,post⟩
    next out =>
      obtain ⟨_,check,last⟩ := unpack rest
      cases last
      have no : expected = .typeError := of_decide_eq_true (guarded check)
      cases no
      exact ⟨b,.refuse found (TypedViewKey.key small) arg
        (TypedViewDefine.refused x image small out _),image⟩

theorem steps (image : Image e le s b) (ok : run ctx.layout s xs = true) :
    Steps ctx e le s b xs := by
  induction xs generalizing s b with
  | nil => exact .stop image
  | cons op rest ih =>
    rw [run] at ok
    cases ran : next ctx.layout s op with
    | none => rw [ran] at ok; cases ok
    | some next =>
      rw [ran] at ok
      obtain ⟨_,move,post⟩ := advanced image ran
      exact .more image move (ih post ok)

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  intro e le
  obtain ⟨ready,commands⟩ := Bool.and_eq_true_iff.mp ok
  have start := opened ready e le
  obtain ⟨aligned,fit⟩ := IteratorResize.construct (r:=full) (n:=4) (by decide) e
  exact ⟨start,⟨aligned,fit,rfl⟩,steps start.blank commands⟩

end JsProof.Test262.TypedDefineSeries
