import Test262StringNormalArgumentSplit

/-! The expression computes a String independently of any expected
result. Chained + on primitive Strings associates to the left. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringNormalArgument
open Objects
open Strings
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open StringNormalize (site)
open StringCalls (ops origin)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open PrimitiveHome (key)
open BoxedBrand (link)
open StringNormalMethod (enter Entered entered fn)
open StringMethodLoan (Site)
open StringSplit (gate gated Gate fields computed Fields slots Dense dense)

def append : Text → List Text → Option Text
  | s,[] => some s
  | s,x::xs => do append (← ArrayJoin.append s x) xs

inductive Appended : Text → List Text → Text → Prop where
  | done : Appended s [] s
  | next : ArrayJoin.append s x = some u → Appended u xs w → Appended s (x::xs) w

theorem appended (ok : append s xs = some w) : Appended s xs w := by
  induction xs generalizing s with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨u,joined,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next joined (ih tail)

inductive Expr where
  | splitJoin (s separator binder : Text)
  | replace (s search replacement : Text)
  | plus (s : Text) (rest : List Text)
  deriving Lean.ToExpr

def evaluate (h : World) : Expr → Option (Text × World)
  | .splitJoin s sep binder => splitJoin h s sep binder
  | .replace s q r => replace h s q r
  | .plus s xs => do return (← append s xs,h)

inductive Evaluated (h : World) : Expr → Text → World → Prop where
  | splitJoin : SplitJoin h s sep binder v t → Evaluated h (.splitJoin s sep binder) v t
  | replace : Replaced h s q r v t → Evaluated h (.replace s q r) v t
  | plus : Appended s xs v → Evaluated h (.plus s xs) v h

theorem evaluated (hit : evaluate h e = some (v,t)) : Evaluated h e v t := by
  cases e with
  | splitJoin => exact .splitJoin (splitJoined hit)
  | replace => exact .replace (replaced hit)
  | plus =>
    obtain ⟨_,ok,done⟩ := Assign.bind_some_iff.mp hit
    cases done
    exact .plus (appended ok)

end JsProof.Test262.StringNormalArgument
