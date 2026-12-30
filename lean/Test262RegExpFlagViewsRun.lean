import Test262RegExpFlagViewsView

/-! A thrown TypeError has its own assertion path. Each statement
uses the preceding state and retains its allocations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagViews
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpFlags (Flag)
open RegExpInventory (Target extract Extracted extracted)
open StringFlags (prototype reading)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype callId)
open PrimitiveHome (key)

structure Statement where
  expr : View
  expected : Option Text
  deriving Lean.ToExpr

abbrev Program := List Statement

def Statement.want (s : Statement) : Objects.Completion Objects.Value :=
  match s.expected with
  | none => .typeError
  | some text => .normal (.primitive (.text text))

def Statement.path (s : Statement) := if s.expected.isSome then [] else [typeError]

def run : StringFlags.Realm → Program → Option StringFlags.Realm
  | r,[] => some r
  | r,s :: ss => do
    if resolve r.heap s.path then
      let ((a,t),scope) ← view r s.expr
      if a = s.want then run ⟨t,scope⟩ ss else none
    else none

inductive Ran : StringFlags.Realm → Program → StringFlags.Realm → Prop
  | done : Ran r [] r
  | next : Resolved r.heap s.path →
    Viewed r s.expr (s.want,t) scope → Ran ⟨t,scope⟩ ss y → Ran r (s :: ss) y

theorem ran (ok : run r p = some y) : Ran r p y := by
  induction p generalizing r with
  | nil => cases ok;exact .done
  | cons s ss ih =>
    rw [run] at ok
    split at ok
    next path =>
      obtain ⟨⟨⟨a,t⟩,scope⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
      dsimp only at ok
      split at ok
      next equal =>
        subst a
        exact .next (resolved path) (viewed made) (ih ok)
      next => cases ok
    next => cases ok

def check (p : Program) := (run initial p).isSome
def Verified (p : Program) := ∃ y, Ran initial p y

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases e : run initial p with
  | none => rw [e] at ok;cases ok
  | some t => exact ⟨t,ran e⟩

end JsProof.Test262.RegExpFlagViews
