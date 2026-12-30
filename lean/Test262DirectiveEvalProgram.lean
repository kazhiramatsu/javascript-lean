import Test262DirectiveEvalGenerated
import Test262EvalInheritedStrict

/-!
A syntax fault uses a fresh error in the evaluator's own realm. Predicate
checks distinguish constructor equality from prototype inheritance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectiveEval
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)
open Directive (Body effective localMode key number leading active_iff textMessage)
open EvalResult (Site Decoded Engine Performs perform perform_iff)


inductive Claim where
  | caught
  | raises
  | normal
  | values (a b : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | direct (parent : Body) (src : Text) (test : Claim)
  | generated (parent : Body) (body : Text) (test : Claim)
  deriving Repr, Lean.ToExpr

def Claim.valid (mode : Bool) (n : Nat) (next : Option Nat) : Claim → Bool
  | .caught | .raises => mode
  | .normal => !mode
  | .values a b => !mode && decide (a = n ∧ next = some b)

def approved : Program → Bool
  | .direct parent src test =>
    match readInner false src with
    | none => false
    | some i => (decide (test ≠ .normal)) && test.valid (effective (localMode parent) i.code) i.n i.second
  | .generated parent v test =>
    match readFunction v with
    | none => false
    | some g =>
      match readInner true g.src with
      | none => false
      | some i => test.valid (effective (g.mode (localMode parent)) i.code) i.n g.later

def Fault :=
  let f := EvalInherited.fault EvalInherited.initial
  f.2.globals = EvalInherited.initial.globals ∧
  EvalStrictness.inherited f.1 f.2 = some (.object EvalInherited.syntaxCtor) ∧
  f.2.functions.instanceTest f.1 EvalInherited.syntaxCtor = some true

theorem identity_check : Fault :=
  ⟨(EvalInherited.freshFault EvalInherited.initial).1,EvalInherited.inherited_syntax rfl,rfl⟩

def Saw (c : EvalResult.Completion) (t : Object) (k : Key) : Claim → Prop
  | .caught | .raises => Fault ∧ c = .syntaxError ∧ t.own pubKey = none ∧ t.own k = none
  | .normal => c = .normal .undef
  | .values a b => t.own pubKey = some (.fresh (number a)) ∧ t.own k = some (.fresh (number b))

def Direct (parent : Body) (src : Text) (test : Claim) (i : Inner) :=
  let mode := localMode parent
  test ≠ .normal ∧ readInner false src = some i ∧
  Entered mode false src i ∧
  test.valid (effective mode i.code) i.n i.second = true ∧
  Saw (delivered mode false i) (returned mode false i) extraKey test

/-- Successful global declarations are observed directly. The nested
callback form is only certified when the eval rejects before declaration. -/
theorem direct_ok {src : Text} {test : Claim} {i : Inner} {parent : Body}
    (read : readInner false src = some i)
    (form : test ≠ .normal)
    (ok : test.valid (effective (localMode parent) i.code) i.n i.second = true) :
    Direct parent src test i := by
  refine ⟨form,read,performed _ read,ok,?_⟩
  cases test with
  | caught | raises =>
    exact ⟨identity_check,no_declarations ok⟩
  | normal => exact (form rfl).elim
  | values a b =>
    change (!effective (localMode parent) i.code && decide _) = true at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨mode,numbers⟩ := ok
    obtain ⟨rfl,has⟩ := of_decide_eq_true numbers
    rw [Bool.not_eq_true'] at mode
    rw [Saw,returned,mode]
    exact ⟨(writes i false).1,(writes i false).2.1.trans (by rw [has]; rfl)⟩

def madeResult (mode : Bool) (g : Generated) (i : Inner) : EvalResult.Completion × Object :=
  if effective (g.mode mode) i.code then (.syntaxError,initial)
  else (.normal .undef,after i.n g.later)

def Constructed (parent : Body) (v : Text) (test : Claim) (g : Generated) (i : Inner) :=
  let mode := localMode parent
  let out := madeResult mode g i
  readFunction v = some g ∧ Created v g ∧
  readInner true g.src = some i ∧
  Entered (g.mode mode) true g.src i ∧
  call mode g = some out ∧
  test.valid (effective (g.mode mode) i.code) i.n g.later = true ∧
  Saw out.1 out.2 lastKey test

theorem built_ok {v : Text} {g : Generated} {test : Claim} {i : Inner} {parent : Body}
    (body : readFunction v = some g)
    (read : readInner true g.src = some i)
    (ok : test.valid (effective (g.mode (localMode parent)) i.code) i.n g.later = true) :
    Constructed parent v test g i := by
  refine ⟨body,created body,read,performed _ read,invoked _ read,ok,?_⟩
  cases test with
  | caught | raises =>
    change effective _ _ = true at ok
    rw [madeResult,ok]
    exact ⟨identity_check,rfl,rfl,rfl⟩
  | normal =>
    change (!effective _ _) = true at ok
    rw [Bool.not_eq_true'] at ok
    rw [madeResult,ok];rfl
  | values a b =>
    change (!effective _ _ && decide _) = true at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨mode,numbers⟩ := ok
    obtain ⟨rfl,has⟩ := of_decide_eq_true numbers
    rw [Bool.not_eq_true'] at mode
    rw [madeResult,mode]
    exact ⟨(writes_after i.n g).2.1,(writes_after i.n g).2.2.1.trans (by rw [has];rfl)⟩

end JsProof.Test262.DirectiveEval
