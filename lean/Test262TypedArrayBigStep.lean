import Test262TypedArrayBigStore

/-! Each direct assignment has the original receiver and an observed
completion. A thrown conversion cannot write a single element, even
when the receiver has no property at this numeric index. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBigConversion
open Objects TypedArrays
open TypedArrayWrite (Layout State Mutation)
open TypedArrayUpdate (Image Mirrors Preserves numeric numeric_iff)
open TypedArrayIndex (Query Classified Answers observed)
open Values (Number)

inductive Verdict where
  | success
  | typeError
  | syntaxError
  deriving Repr, Lean.ToExpr

inductive Op where
  | query (q : Query)
  | write (key : Key) (v : Operand) (answer : Verdict)
  deriving Repr, Lean.ToExpr

def write (k : Element) (a : Image) (n : Number) (x : Operand) (answer : Verdict) :=
  match convert x,answer with
  | some (.value z),.success => store k a n z
  | some .typeError,.typeError | some .syntaxError,.syntaxError => some a
  | _,_ => none

def step (k : Element) (a : Image) : Op → Option Image
  | .query q => do
    let n ← numeric q.key
    if observed q.access (a.own n) = some (.primitive q.expected) then some a else none
  | .write key x e => do
    let n ← numeric key
    write k a n x e

variable {S : Type} {a b : Image} {c : Layout} {s t : State S} {n : Number}

inductive Write (c : Layout) (s : State S) (n : Number) (x : Operand) :
    Verdict → State S → Prop where
  | success {t : State S} : Output x (.value z) → Mutation c s n (.big z) t → Write c s n x .success t
  | syntaxError : Output x .syntaxError → Write c s n x .syntaxError s
  | typeError : Output x .typeError → Write c s n x .typeError s

theorem Write.unchanged (done : Write c s n x answer t) (abrupt : answer ≠ .success) :
    t = s := by
  cases done with
  | success => exact False.elim (abrupt rfl)
  | _ => rfl

theorem Write.setAt (big : TypedArrayWrite.isBig c.view.element = true)
    (done : Write c s n x .success t) (key : Key)
    (hook : TypedArrayWrite.Primitive S) (call : Calls S) :
    ∃ z, Output x (.value z) ∧ TypedArrayWrite.SetAt hook call c s key n
      (.primitive (.big z)) (.object c.id) (.normal true,t) := by
  cases done with
  | success conversion effect =>
    exact ⟨_,conversion,.same rfl (dispatched big effect hook)⟩

theorem invalid_syntax (bad : ∀ z, ¬ BigIntText.Literal text z) :
    Write c s n (.literal (.primitive (.text text))) .syntaxError s :=
  .syntaxError (malformed.mpr bad)

theorem numeric_type (num : Number) :
    Write c s n (.literal (.primitive (.number num))) .typeError s :=
  .typeError (output_iff.mp rfl)

theorem written (original : Mirrors a c s)
    (ok : write c.view.element a n x answer = some b) :
    ∃ t, Write c s n x answer t ∧ Mirrors b c t := by
  unfold write at ok
  split at ok
  next z value =>
    obtain ⟨t,committed,mirror⟩ := stored original ok
    exact ⟨t,.success (output_iff.mp value) committed,mirror⟩
  next typ => cases ok;exact ⟨s,.typeError (output_iff.mp typ),original⟩
  next bad => cases ok;exact ⟨s,.syntaxError (output_iff.mp bad),original⟩
  next => cases ok

inductive Transition (c : Layout) (s : State S) : Op → State S → Prop where
  | query : Answers (c.snapshot s) q → Transition c s (.query q) s
  | write {n : Number} {t : State S} : TypedArrayWrite.isBig c.view.element = true →
      Classified key (.numeric n) → Write c s n x answer t →
      Transition c s (.write key x answer) t

theorem Transition.preserves (h : Transition c s op t) : Preserves c s t := by
  cases h with
  | query => exact .refl
  | write _ _ effect =>
    cases effect with
    | success _ change => exact change.frame
    | _ => exact .refl

theorem stepped (big : TypedArrayWrite.isBig c.view.element = true)
    (original : Mirrors a c s) (ok : step c.view.element a op = some b) :
    ∃ t, Transition c s op t ∧ Mirrors b c t := by
  cases op with
  | query q =>
    obtain ⟨n,route,last⟩ := Assign.bind_some_iff.mp ok
    split at last
    next seen =>
      cases last
      have tag := numeric_iff.mp route
      rw [original.own] at seen
      exact ⟨s,.query ⟨n,tag,seen,TypedArrayIndex.no_lookup tag _⟩,original⟩
    next => cases last
  | write =>
    obtain ⟨_,route,run⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,effect,mirror⟩ := written original run
    exact ⟨t,.write big (numeric_iff.mp route) effect,mirror⟩

end JsProof.Test262.TypedArrayBigConversion
