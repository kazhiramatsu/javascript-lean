import Test262RegExpTestCursor
import Test262RegExpFlagEntriesScan

/-! The expectation is a closed data record or null. Observe the
lastIndex first, then non-nullness, length, elements and match index. -/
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

structure Winning where
  last : Nat
  items : List Text
  start : Nat
  deriving Lean.ToExpr

abbrev Expect := Option Winning

def elements (h : World) (arr : ObjectId) : Nat → List Text → Bool
  | _,[] => true
  | j,t::ts => read h arr (Assign.indexKey j) (.text t) && elements h arr (j+1) ts

inductive Elements (h : World) (arr : ObjectId) : Nat → List Text → Prop where
  | done : Elements h arr j []
  | next : Saw h arr (Assign.indexKey j) (.text t) → Elements h arr (j+1) ts →
      Elements h arr j (t::ts)

theorem read_all (ok : elements h arr j ts = true) : Elements h arr j ts := by
  induction ts generalizing j with
  | nil => exact .done
  | cons t ts ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (saw head) (ih rest)

def inspect (h : World) (rx : ObjectId) (a : AnswerId) : Expect → Bool
  | none => read h rx lastKey (.number (.ofNat 0)) && a.isNone
  | some x => read h rx lastKey (.number (.ofNat x.last)) &&
    match a with
    | none => false
    | some arr =>
      (read h arr Assign.lengthKey (.number (.ofNat x.items.length)) && elements h arr 0 x.items) &&
        read h arr RegExpUnit.indexKey (.number (.ofNat x.start))

inductive Inspected (h : World) (rx : ObjectId) : AnswerId → Expect → Prop where
  | miss : Saw h rx lastKey (.number (.ofNat 0)) → Inspected h rx none none
  | hit : Saw h rx lastKey (.number (.ofNat x.last)) →
      Saw h arr Assign.lengthKey (.number (.ofNat x.items.length)) → Elements h arr 0 x.items →
      Saw h arr RegExpUnit.indexKey (.number (.ofNat x.start)) → Inspected h rx (some arr) (some x)

theorem inspected (ok : inspect h rx a e = true) : Inspected h rx a e := by
  cases e with
  | none =>
    obtain ⟨reset,miss⟩ := Bool.and_eq_true_iff.mp ok
    cases a with
    | none => exact .miss (saw reset)
    | some => cases miss
  | some x =>
    obtain ⟨cursor,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases a with
    | none => cases rest
    | some arr =>
      obtain ⟨entries,start⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨size,items⟩ := Bool.and_eq_true_iff.mp entries
      exact .hit (saw cursor) (saw size) (read_all items) (saw start)

end JsProof.Test262.RegExpStickyTable
