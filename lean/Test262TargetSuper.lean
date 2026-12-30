import Test262TargetSuperParents
import Test262TargetSuperGetter

/-!
Parse the constructor chain and super property access using the exact class bodies and assertion operands, with ordinary Script strictness outside the always-strict class bodies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TargetSuper
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)
open CallTarget (slot global read save call null initial Store enter)

abbrev lex := TemplateValues.lex

inductive Name where
  | base | parent | child | absent
  deriving Repr, Lean.ToExpr

def Name.inConstructor : Name → V
  | .base => .object 7
  | .parent => .object 9
  | .child => Constructor.target
  | .absent => .undef

def Name.inProperty : Name → Option V
  | .base => none
  | .parent => some (.object 7)
  | .child => some Accessor.target
  | .absent => some .undef

inductive Program where
  | constructors (expectedParent expectedBase : Name)
  | getter (expected : Name)
  deriving Repr, Lean.ToExpr

def approved : Program → Bool
  | .constructors p b =>
    decide (p.inConstructor = Constructor.target ∧ b.inConstructor = Constructor.target)
  | .getter n => decide (n.inProperty = some .undef)

def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧
  match p with
  | .constructors a b =>
    Constructor.Complete strict ∧ a.inConstructor = Constructor.target ∧ b.inConstructor = Constructor.target
  | .getter n => Accessor.Layout strict ∧ Accessor.Selected ∧ n.inProperty = some .undef

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | constructors a b => exact ⟨Constructor.complete strict,of_decide_eq_true ok⟩
  | getter n => exact ⟨Accessor.layout strict,Accessor.selected,of_decide_eq_true ok⟩

def assertion (name : String) (base : Bool) (ts : Tokens) : Option (Name × Tokens) := do
  let ⟨.word n,_⟩ :: t ← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] ts | none
  let expected ← match n with
    | "Base" => if base then pure Name.base else none
    | "Parent" => pure Name.parent
    | "Child" => pure Name.child
    | "undefined" => pure Name.absent
    | _ => none
  return (expected,← CallTarget.checkEnd t)

def classHead (name : String) := take [.word "class",.word name]
def ctor := take [.word "constructor",.lp,.rp,.lc]
def child (ts : Tokens) : Option Tokens := do take [.word "extends",.word "Parent",.lc] (← classHead "Child" ts)
def superCall := take [.word "super",.lp,.rp,.semi]
def create := take [.rc,.rc,.word "new",.word "Child",.lp,.rp,.semi]

def record (name : String) :=
  take [.word name,.eq,.word "new",.dot,.word "target",.semi]

def constructors (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "baseNewTarget",.comma,.word "parentNewTarget",.semi] ts
  let t ← ctor (← take [.lc] (← classHead "Base" t))
  let t ← take [.rc,.rc] (← record "baseNewTarget" t)
  let t ← ctor (← take [.word "extends",.word "Base",.lc] (← classHead "Parent" t))
  let t ← take [.rc,.rc] (← superCall (← record "parentNewTarget" t))
  let t ← create (← superCall (← ctor (← child t)))
  let (p,t) ← assertion "parentNewTarget" true t
  let (b,[]) ← assertion "baseNewTarget" true t | none
  return .constructors p b

def getter (ts : Tokens) : Option Program := do
  let t ← classHead "Parent" (← CallTarget.declaredTarget ts)
  let t ← take [.lc,.word "get",.word "attr",.lp,.rp,.lc] t
  let t ← take [.rc,.rc] (← CallTarget.saved t)
  let t ← superCall (← ctor (← child t))
  let t ← create (← take [.word "super",.dot,.word "attr",.semi] t)
  let (n,[]) ← assertion "newTarget" false t | none
  return .getter n

def parse (ts : Tokens) := constructors ts <|> getter ts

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
    TemplateValues.Scanner.Scanned [] false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,TemplateValues.scanned scan,parsed,run.1⟩

end JsProof.Test262.TargetSuper
