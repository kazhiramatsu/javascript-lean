import Test262RegExpMatchDepthArray
import Test262RegExpSweepInput

/-! A literal and a captured text both use their own String wrapper's
length slot. The reader decodes raw UTF-8, code point escapes and UTF-16
escapes before computing the observable code-unit length. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchDepth
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpMatch (Lookup)
open Assign (indexKey)

inductive Operand where
  | direct (s : Text)
  | captured (e : RegExpMeasured.Expr) (n : Nat)
  deriving Lean.ToExpr

def operand : Operand → Option (Text × World)
  | .direct s => some (s,initial)
  | .captured e n => do
    let (.object i,h) ← evaluate e initial | none
    let (.primitive (.text s),t) ← StringMutation.read h i (indexKey n) | none
    return (s,t)

inductive Obtained : Operand → Text → World → Prop where
  | direct : Obtained (.direct s) s initial
  | captured : Evaluated e initial (.object i) h →
      (Lookup.mk i (indexKey n) (.primitive (.text s))).Read h → Obtained (.captured e n) s h

theorem obtained (ok : operand a = some (s,h)) : Obtained a s h := by
  cases a with
  | direct => cases ok;exact .direct
  | captured =>
    obtain ⟨⟨v,t⟩,hit,more⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive | symbol => cases more
    | object i =>
      obtain ⟨⟨v,u⟩,read,last⟩ := Assign.bind_some_iff.mp more
      have eq := RegExpExecReuse.preserved read
      subst u
      cases v with
      | primitive d =>
        cases d <;> cases last
        exact .captured (evaluated hit) (StringMutation.read_iff.mp read)
      | _ => cases last

def size (a : Operand) (n : Nat) :=
  match operand a with
  | some (s,_) => Strings.allowed s && s.length ≤ Arrays.maxLength && decide (s.length = n)
  | _ => false

def Sized (a : Operand) (n : Nat) :=
  ∃ s h, Obtained a s h ∧ RegExpSweep.Length s h ∧ s.length = n

theorem sized (ok : size a n = true) : Sized a n := by
  unfold size at ok
  split at ok
  next s h hit =>
    obtain ⟨both,eq⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨valid,small⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨s,h,obtained hit,RegExpSweep.length _ valid (of_decide_eq_true small) h,
      of_decide_eq_true eq⟩
  next => cases ok


end JsProof.Test262.RegExpMatchDepth
