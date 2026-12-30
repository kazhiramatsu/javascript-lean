import Test262RegExpStickyTableInspect

/-! Recover the exact position and the subsequent write from a normal
sticky call. The subject length and the start are independent of all
expected records. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpStickyTable
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World getter)
open RegExpCore (AnswerId)
open RegExpExec (lastKey)
open RegExpExecArguments (read Saw saw)
open RegExpMatchReject (put written)
open RegExpSteps (ops)
open RegExpModifier (Source createRx Entered entered)
open RegExpContext (Literal invoke Invoked invoked)
open Objects.RegExpContext (CursorWrite cursor_write)
open Objects.RegExpContext (Rule)
open RegExpCore (Hit last Written Materialized)

def request (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))
def before (rx : ObjectId) (n : Nat) : RegExpMatch.Lookup := ⟨rx,lastKey,request n⟩

theorem start {p : Rule} (flag : p.sticky = true) (bound : n ≤ ArraySearch.limit)
    (hit : p.Selected s (.ofNat n) (some x)) : x.start.index = n := by
  have state : p.header.stateful = true := by
    change (p.global || p.sticky) = true
    rw [flag,Bool.or_true]
  have exactIndex : p.header.start (.ofNat n) = n := by
    rw [RegExpCore.Code.start,ite_eq_left state]
    exact ArraySearch.length_nat bound
  unfold Rule.Selected at hit
  rw [exactIndex,flag] at hit
  dsimp only at hit
  split at hit
  next =>
    generalize s.drop n = rest at hit
    cases hit with
    | found => rfl
    | retry _ bad => cases bad
  next => cases hit

def Chosen (n : Nat) : Option Hit → Prop
  | none => True
  | some x => x.start.index = n

def Execution (p : Rule) (rx n : Nat) (s : Text) (h : World) (a : AnswerId) (t : World) :=
  ∃ r z, p.Selected s (.ofNat n) r ∧ Chosen n r ∧
    Written ops rx (last r) h (.normal true,z) ∧
    Materialized ops.arrayPrototype s p.count z r (.normal a,t)

theorem exact_call {p : Rule} (flag : p.sticky = true) (small : n ≤ ArraySearch.limit)
    (valid : Text.Representable s) (prior : (before rx n).Read h)
    (call : Invoked p rx .exec (.text s) h (.normal a,t)) :
    Execution p rx n s h a t := by
  obtain ⟨v,u,cast,_,ran⟩ := call.entered
  have same := Option.some.inj ((Strings.coerce_iff.mpr cast).symm.trans
    (Strings.coerce_iff.mpr (RegExpLiveCursor.cast_text valid)))
  cases same
  have state : p.header.stateful = true := by
    change (p.global || p.sticky) = true
    rw [flag,Bool.or_true]
  obtain ⟨old,w,num,y,r,z,read,convert,choose,write,output⟩ := cursor_write ran state
  have saved := Get.deterministic read prior
  cases saved
  have numeric : Strings.toNumber ops.strings h (request n) = some (.normal (.ofNat n),h) := by rfl
  have sameNum := Option.some.inj ((Strings.coerce_iff.mpr convert).symm.trans numeric)
  cases sameNum
  refine ⟨r,z,choose,?_,write,output⟩
  cases r with
  | none => trivial
  | some => exact start flag small choose

end JsProof.Test262.RegExpStickyTable
