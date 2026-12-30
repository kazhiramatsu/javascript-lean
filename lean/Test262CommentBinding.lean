import Test262CommentBindingState

/-!
Comments can separate tokens, but cannot supply a missing operand or strip a line terminator before postfix ++. Each initializer is followed by a check on the value read from its own binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CommentBinding
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open NumericGlobals (Store Local)

structure Strings where
  a : Text
  checkA : Text
  b : Text
  checkB : Text
  deriving Repr, Lean.ToExpr

structure Program where
  n : Nat
  expected : Nat
  tail : Option Strings
  deriving Repr, Lean.ToExpr

def approved (p : Program) : Bool :=
  decide (p.n = p.expected) && match p.tail with
  | none => true
  | some t => decide (t.a = t.checkA ∧ t.b = t.checkB)

def Observed (strict : Bool) (p : Program) : Prop :=
  approved p = true ∧ p.n = p.expected ∧
  Initialized strict p.tail.isSome p.n ∧
  Updated strict p.tail.isSome p.n ∧
  match p.tail with
  | none => True
  | some t => t.a = t.checkA ∧ t.b = t.checkB ∧ Saved strict p.n t.a t.b

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  have hit := Bool.and_eq_true_iff.mp ok
  refine ⟨ok,of_decide_eq_true hit.1,initialized ..,updated ..,?_⟩
  have right := hit.2
  cases h : p.tail with
  | none => trivial
  | some t =>
    rw [h] at right
    have eq : t.a = t.checkA ∧ t.b = t.checkB := of_decide_eq_true right
    exact ⟨eq.1,eq.2,saved ..⟩

abbrev lex := WhiteLex.lex

def bare (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "y",.semi] ts
  textMessage (← take [.word "undefined"] (← Directive.assertValue "y" t))

def probe (ts : Tokens) : Option Tokens := do
  let t ← take [.word "this",.dot,.word "y"] ts
  let t ← Directive.continuation t
  textMessage (← take [.increment,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "isNaN",.lp,.word "y",.rp,.comma,.word "true"] t)

def texts (ts : Tokens) : Option (Text × Text × Tokens) := do
  let (s,t) ← string (← take [.word "var",.word "string",.eq] ts)
  let (v,t) ← string (← Directive.assertValue "string" (← Directive.endLiteral t))
  return (s,v,← textMessage t)

def parse (ts : Tokens) : Option Program := do
  let (n,t) ← Directive.variableStatement "x" ts
  let (expected,t) ← Directive.checkedNumber "x" t
  let t ← bare t
  if let some u := bare t then
    let (a,v,t) ← texts (← probe u)
    let (b,w,[]) ← texts t | none
    return ⟨n,expected,some ⟨a,v,b,w⟩⟩
  let [] ← probe t | none
  return ⟨n,expected,none⟩


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    WhiteLex.Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,WhiteLex.scanned scan,parsed,run.1⟩

end JsProof.Test262.CommentBinding
