import ObjectStringCaseLaws
import Test262StringLocaleRealm
import Test262StringCaseRead

/-! The receiver, expected value and optional diagnostic are String
literals. No assertion can change the prototype or access user code.
The reader consumes every statement including its explicit semicolon. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringLocaleUnicode
open Objects Objects.Strings
open Casing (Direction)
open Values (Text)

structure Action where
  direction : Direction
  subject : Text
  expected : Text
  deriving Lean.ToExpr

abbrev Program := List Action
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)

def assertion : Reader Action
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .text x :: .dot :: .word name :: .lp :: .rp :: .comma :: .text z :: xs => do
    return (⟨← StringLocale.direction name,x,z⟩,← StringCase.Parser.close xs)
  | _ => none

def read : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,xs => do
    let (item,rest) ← assertion xs
    return item :: (← read n rest)
  | 0,_ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read ts.length (ts.map (·.kind))

def Action.check (a : Action) := Casing.check a.direction a.subject a.expected

def Action.Valid (a : Action) : Prop :=
  StringLocale.Listed a.direction ∧
  Casing.Direct a.direction a.subject a.expected

theorem Action.check_iff {a : Action} : a.check = true ↔ a.Valid :=
  ⟨fun ok => ⟨StringLocale.listed _,Casing.check_iff.mp ok⟩,
   fun ok => Casing.check_iff.mpr ok.2⟩

/-- Only the argument pairs of this script restrict TransformCase. -/
def domain (p : Program) : LocaleCase.Domain := fun d s =>
  p.any fun a => decide (a.direction = d ∧ a.subject = s)

theorem supplies {a : Action} {p : Program} (member : a ∈ p) :
    domain p a.direction a.subject = true := by
  unfold domain
  induction member with
  | head => rw [List.any_cons,decide_eq_true ⟨rfl,rfl⟩,Bool.true_or]
  | tail _ _ ih => rw [List.any_cons,ih,Bool.or_true]

theorem Action.Valid.runs {S : Type} {a : Action} {p : Program} {engine : LocaleCase.Host}
    (ok : a.Valid) (member : a ∈ p) (host : LocaleCase.Agrees engine (domain p))
    (ops : Ops S) (h : Heap S) :
    LocaleCase.execute engine a.direction ops h (.primitive (.text a.subject)) =
      some (.ok a.expected,h) := by
  refine LocaleCase.Normal.runs ⟨rfl,a.subject,.value (Conversion.Exotic.run_iff.mp rfl) ?_,
    ok.2.1,supplies member,ok.2.2⟩ host
  change (if allowed a.subject then some (Completion.normal a.subject) else none) = _
  exact ite_eq_left (allowed_iff.mpr ok.2.1)

def check : Program → Bool
  | [] => false
  | a :: p => a.check && p.all Action.check

inductive Chain : Program → Prop
  | nil : Chain []
  | cons : a.Valid → Chain rest → Chain (a :: rest)

theorem Chain.append {p q : Program} (x : Chain p) (y : Chain q) : Chain (p ++ q) := by
  induction x with
  | nil => exact y
  | cons ok _ ih => exact .cons ok ih

theorem Chain.each {p : Program} {a : Action} (x : Chain p) (member : a ∈ p) :
    a.Valid := by
  induction x with
  | nil => cases member
  | cons ok _ ih =>
    cases member with
    | head => exact ok
    | tail _ mem => exact ih mem

def Verified (p : Program) : Prop := p ≠ [] ∧ Chain p

theorem Verified.runs {p : Program} {a : Action} {engine : LocaleCase.Host}
    (valid : Verified p) (host : LocaleCase.Agrees engine (domain p)) (member : a ∈ p)
    {S : Type} (ops : Ops S) (h : Heap S) :
    (StringLocale.Listed a.direction ∧ StringMethodLoan.Resolved (StringLocale.site a.direction)
      StringLocale.initial (.object StringCalls.origin) StringLocale.initial) ∧
    LocaleCase.execute engine a.direction ops h (.primitive (.text a.subject)) =
      some (.ok a.expected,h) :=
  ⟨StringLocale.installed _,(valid.2.each member).runs member host ops h⟩

theorem chain {p : Program} (ok : p.all Action.check = true) : Chain p := by
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .cons (Action.check_iff.mp ok.1) (ih ok.2)

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases p with
  | nil => cases ok
  | cons a p =>
    exact ⟨(by intro eq; cases eq), chain (by rw [List.all_cons];exact ok)⟩

end JsProof.Test262.StringLocaleUnicode
