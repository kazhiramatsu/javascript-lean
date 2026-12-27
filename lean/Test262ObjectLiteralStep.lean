import Test262ObjectLiteralExpr

/-!
Each successful observation is backed by the ordered evaluations of
its operands. Legacy throw-if guards use strict equality, whereas
assert.sameValue distinguishes the two signs of zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

inductive Observation where
  | same (left right : V)
  | legacy (left right : V)
  | different (left right : V)
  | own
  | helper
  | referenceError
  deriving Repr

abbrev Next := Store × Option Observation

def step (helper : Bool) (h : Store) : Statement → Option Next
  | .declare _ none => some (h,none)
  | .declare x (some e) => do
    let (v,a) ← e.eval h
    return (← bind a x v,none)
  | .assign x entries => do
    let (v,a) ← build h entries
    return (← bind a x v,none)
  | .write x k v => do return (← writeAt h x k v,none)
  | .evaluate code => do return ((← evaluate h code).2,none)
  | .discard es => do return ((← build h es).2,none)
  | .same a b => do
    let (x,m) ← a.eval h
    let (y,t) ← b.eval m
    guard (Test262.Properties.same x y)
    return (t,some (.same x y))
  | .guardEq a b => do
    let (x,m) ← a.eval h
    let (y,t) ← b.eval m
    guard (DescriptorScripts.strictEq x y)
    return (t,some (.legacy x y))
  | .different a b => do
    let (x,m) ← a.eval h
    let (y,t) ← b.eval m
    guard (DescriptorScripts.strictEq x y = false)
    return (t,some (.different x y))
  | .own direct x k => do return (← owner h direct x k,some .own)
  | .verify x k e => do return (← verifyAt helper h x k e,some .helper)

inductive Step (helper : Bool) (h : Store) : Statement → Next → Prop where
  | reserve : Step helper h (.declare x none) (h,none)
  | declare : Initialized h v a e → bind a x v = some t →
      Step helper h (.declare x (some e)) (t,none)
  | assign : Built h es v a → bind a x v = some t →
      Step helper h (.assign x es) (t,none)
  | write : Written h x k v t → Step helper h (.write x k v) (t,none)
  | evaluate : Evaluated h code v t → Step helper h (.evaluate code) (t,none)
  | discard : Built h es v t → Step helper h (.discard es) (t,none)
  | same : PairEval h a b x y t → x = y →
      Step helper h (.same a b) (t,some (.same x y))
  | legacy : PairEval h a b x y t → DescriptorScripts.strictEq x y = true →
      Step helper h (.guardEq a b) (t,some (.legacy x y))
  | different : PairEval h a b x y t → DescriptorScripts.strictEq x y = false →
      Step helper h (.different a b) (t,some (.different x y))
  | own : owner h direct x k = some t → Step helper h (.own direct x k) (t,some .own)
  | verify : Verified helper h x k e t → Step helper h (.verify x k e) (t,some .helper)

theorem step_sound {helper h s out} (ok : step helper h s = some out) : Step helper h s out := by
  cases s with
  | declare x e =>
    cases e with
    | none => cases ok; exact .reserve
    | some e =>
      rw [step] at ok
      obtain ⟨⟨v,a⟩,seen,ok⟩ := Defaults.splitBind ok
      obtain ⟨_,store,ok⟩ := Defaults.splitBind ok
      cases ok; exact .declare (Initial.eval_sound seen) store
  | assign =>
    rw [step] at ok
    obtain ⟨⟨v,a⟩,made,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,store,ok⟩ := Defaults.splitBind ok
    cases ok; exact .assign (build_sound made) store
  | write =>
    rw [step] at ok
    obtain ⟨_,ran,ok⟩ := Defaults.splitBind ok
    cases ok; exact .write (writeAt_sound ran)
  | evaluate =>
    rw [step] at ok
    obtain ⟨⟨_,_⟩,ran,ok⟩ := Defaults.splitBind ok
    cases ok; exact .evaluate (evaluate_sound ran)
  | discard =>
    rw [step] at ok
    obtain ⟨⟨_,_⟩,ran,ok⟩ := Defaults.splitBind ok
    cases ok; exact .discard (build_sound ran)
  | same =>
    rw [step] at ok
    obtain ⟨⟨x,m⟩,left,ok⟩ := Defaults.splitBind ok
    obtain ⟨⟨y,_⟩,right,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,test,ok⟩ := Defaults.splitBind ok
    cases ok; exact .same ⟨m,left,right⟩ ((Test262.Properties.same_iff x y).mp (allowed test))
  | guardEq =>
    rw [step] at ok
    obtain ⟨⟨_,m⟩,left,ok⟩ := Defaults.splitBind ok
    obtain ⟨⟨_,_⟩,right,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,test,ok⟩ := Defaults.splitBind ok
    cases ok; exact .legacy ⟨m,left,right⟩ (allowed test)
  | different =>
    rw [step] at ok
    obtain ⟨⟨_,m⟩,left,ok⟩ := Defaults.splitBind ok
    obtain ⟨⟨_,_⟩,right,ok⟩ := Defaults.splitBind ok
    obtain ⟨_,test,ok⟩ := Defaults.splitBind ok
    cases ok; exact .different ⟨m,left,right⟩ (allowed test)
  | own =>
    rw [step] at ok
    obtain ⟨_,ran,ok⟩ := Defaults.splitBind ok
    cases ok; exact .own ran
  | verify =>
    rw [step] at ok
    obtain ⟨_,ran,ok⟩ := Defaults.splitBind ok
    cases ok; exact .verify (verifyAt_sound ran)
end JsProof.Test262.ObjectLiteral
