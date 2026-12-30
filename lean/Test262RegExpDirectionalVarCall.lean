import Test262RegExpDirectionalVarInput

/-! A direct exec uses the receiver cell allocated at the var initializer.
Every call reads from the heap produced by the preceding assertion.
New String.match arguments are separate fresh RegExp literals. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.RegExpDirectionalVar
open Objects
open Values (Text)
open StringScripts (World getter)
open RegExpIterator (globalId)
open StringBoundGlobal (place Placed placed)
open RegExpDirectional (Literal Frame Expected)
open PrimitiveHome (key)

open RegExpDirectional (direct Direct direct_ok call Called called inspect)

inductive Action where
  | matching (p : Literal)
  | exec (s : Text)
  deriving Lean.ToExpr

def invoke (h : World) : Cell → Action → Option (Objects.Value × World)
  | .input s,.matching p => call p s h .matching
  | .pattern p x,.exec s => if Strings.allowed s then direct x p.rule s h else none
  | _,_ => none

inductive Invoked (h : World) : Cell → Action → Objects.Value → World → Prop where
  | matching : Called p s h .matching result w → Invoked h (.input s) (.matching p) result w
  | exec : Text.Representable s → Direct x p.rule s h result w →
      Invoked h (.pattern p x) (.exec s) result w

theorem invoked (ok : invoke h v a = some (r,t)) : Invoked h v a r t := by
  unfold invoke at ok
  split at ok
  · exact .matching (called ok)
  · split at ok
    next yes => exact .exec (Strings.allowed_iff.mp yes) (direct_ok ok)
    next => cases ok
  · cases ok

def execute (e : Env) (name : String) (a : Action) (expected : Expected) : Option Env := do
  let v ← e.read name
  let (r,t) ← invoke e.heap v a
  let w ← inspect t r expected
  return {e with heap := w}

def Executed (e : Env) (name : String) (a : Action) (expected : Expected) (u : Env) :=
  ∃ v r t, Observed e name v ∧ Invoked e.heap v a r t ∧
    RegExpDirectional.Observed t r expected u.heap ∧ u.cells = e.cells

theorem executed (ok : execute e name a expected = some u) : Executed e name a expected u := by
  obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,test,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨v,r,t,observed read,invoked hit,RegExpDirectional.observed test,rfl⟩

theorem repeated (first : Executed e name (.exec s) expected u)
    (second : Executed u name (.exec t) want w) :
    ∃ p x r₁ v r₂ z, Observed e name (.pattern p x) ∧ Observed u name (.pattern p x) ∧
      Direct x p.rule s e.heap r₁ v ∧ RegExpDirectional.Observed v r₁ expected u.heap ∧
      Direct x p.rule t u.heap r₂ z ∧ RegExpDirectional.Observed z r₂ want w.heap := by
  obtain ⟨v,r,a,read,hit,seen,cells⟩ := first
  obtain ⟨b,q,z,again,hit₂,seen₂,_⟩ := second
  have same : e.binding name = u.binding name := by rw [Env.binding,Env.binding,cells]
  cases Option.some.inj (read.1.symm.trans (same.trans again.1))
  cases hit with
  | exec _ one =>
    cases hit₂ with
    | exec _ two => exact ⟨_,_,r,a,q,z,read,again,one,seen,two,seen₂⟩

end JsProof.Test262.RegExpDirectionalVar
