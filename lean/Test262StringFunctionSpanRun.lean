import Test262StringFunctionSpanSlice

/-! Complete the non-throwing branch for every pair of conforming
display strings. No literal formatting or source visibility is assumed.
The functions in the diagnostic are skipped exactly on this branch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringFunctionSpan
open Objects
open Objects.Strings (Segment)
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open StringReplaceConstruct (functionBinding functionPrototypeBinding)

inductive Route where
  | slice (width : Nat)
  | substring
  deriving Lean.ToExpr, DecidableEq

def Route.op : Route → Segment
  | .slice _ => .slice
  | .substring => .substring

structure Program where
  name : String
  route : Route
  value : Text
  expected : Text
  deriving Lean.ToExpr

def selected (v t : Text) : Route → Bool
  | .slice n => decide (n ≤ 8) && decide (CallableNumeric.extended v = some .nan) &&
      decide (take v n = t)
  | .substring => decide (t = [])

def Returned (s : Display) (v t : Text) : Route → Prop
  | .slice n => Nested s v n t
  | .substring =>
    Call .substring s v fn nilValue (.object (generated .substring)) s.declaredText
      .posZero .nan t

theorem returned (ok : selected v t route = true) (valid : Display.Valid s)
    (allowed : Strings.allowed v = true) : Returned s v t route := by
  cases route with
  | substring =>
    have eq : t = [] := of_decide_eq_true ok
    subst t
    exact substring valid v
  | slice n =>
    rw [selected,Bool.and_eq_true,Bool.and_eq_true] at ok
    have eq : take v n = t := of_decide_eq_true ok.2
    subst t
    exact nested valid allowed (of_decide_eq_true ok.1.2) (of_decide_eq_true ok.1.1)

def check (p : Program) :=
  free p.route.op p.name && Strings.allowed p.value && selected p.value p.expected p.route

def Verified (p : Program) :=
  Prepared p.route.op p.name ∧ Text.Representable p.value ∧
    ∀ s, Display.Valid s → Returned s p.value p.expected p.route

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨prepared ok.1.1,Strings.allowed_iff.mp ok.1.2,fun _ valid => returned ok.2 valid ok.1.2⟩

end JsProof.Test262.StringFunctionSpan
