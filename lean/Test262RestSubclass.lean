import Test262RestSubclassEffects
import Test262BindingLex

/-!
The child actuals and the three explicit super arguments are independent. Check the class definitions, loops and both groups of assertions without allowing skipped statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestSubclass
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken)
open ArrayScripts (arrayProto)
open Objects.Assign (lengthKey indexKey)
open RestArguments (object capture Captured global numbers number message same)
open FunctionNew (Store deny)
open TargetSuper (fresh origin extendsFrom constructor proto lexically)

abbrev lex := Destructuring.lexAll

theorem scanned (ok : lex b = .ok ts) : Destructuring.Scanned false (bytes b) ts := by
  unfold lex Destructuring.lexAll at ok
  dsimp only at ok
  cases step : Destructuring.scan ((bytes b).length+1) false (bytes b) with
  | none => rw [step] at ok;cases ok
  | some out => rw [step] at ok;cases ok;exact Destructuring.scan_sound step

structure Program where
  derived : Triple
  baseArgs : Triple
  derivedLength : Nat
  baseLength : Nat
  expectedDerived : List Nat
  expectedBase : List Nat
  deriving Repr, Lean.ToExpr

def approved (p : Program) :=
  decide (p.derivedLength = 3 ∧ p.baseLength = 3 ∧
    p.derived.values = p.expectedDerived.map num ∧ p.baseArgs.values = p.expectedBase.map num)

def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧ Layout strict ∧ Effects strict p.derived p.baseArgs ∧
  Exposed p.derived p.baseArgs ∧
  p.derivedLength = 3 ∧ p.baseLength = 3 ∧
  p.derived.values = p.expectedDerived.map num ∧ p.baseArgs.values = p.expectedBase.map num

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p :=
  ⟨ok,layout strict,effects strict _ _,exposed _ _,of_decide_eq_true ok⟩

def header (name : String) := take [.lc,.word "constructor",.lp,.word "...",.word name,.rp,.lc]

def statements (fieldName binding : String) (ts : Tokens) : Option Tokens := do
  let t ← same ts
  let t ← take [.word "arguments",.dot,.word "length",.comma,
    .word binding,.dot,.word "length"] t
  let t ← message t
  let t ← take [.word "this",.dot,.word fieldName,.eq,.word binding,.semi,
    .word "var",.word "args",.eq,.lb,.rb,.semi] t
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,
    .word "i",.word "<",.word "arguments",.dot,.word "length",.semi,
    .increment,.word "i",.rp,.lc] t
  let t ← take [.word "args",.dot,.word "push",.lp,.word "arguments",.lb,
    .word "i",.rb,.rp,.semi,.rc] t
  take [.word "args",.comma,.word binding,.rp,.semi,.rc,.rc] (← RestCapture.compare t)

def triple (ts : Tokens) : Option (Triple × Tokens) := do
  let ([x,y,z],t) ← numbers .rp 5 (← take [.lp] ts) | none
  pure (⟨x,y,z⟩,← take [.semi] t)

def size (fieldName : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "c",.dot,.word fieldName,.dot,.word "length",.comma] (← same ts)
  let (v,t) ← number t
  pure (v,← message t)

def expected (fieldName : String) (ts : Tokens) : Option (List Nat × Tokens) := do
  let t ← take [.word "c",.dot,.word fieldName] (← RestCapture.compare ts)
  RestCapture.literal t

def parse (ts : Tokens) : Option Program := do
  let t ← header "a" (← take [.word "class",.word "Base"] ts)
  let t ← statements "base" "a" t
  let t ← header "b" (← take [.word "class",.word "Child",.word "extends",.word "Base"] t)
  let (q,t) ← triple (← take [.word "super"] t)
  let t ← statements "child" "b" t
  let (p,t) ← triple (← take [.word "var",.word "c",.eq,.word "new",.word "Child"] t)
  let (a,t) ← size "child" t
  let (b,t) ← size "base" t
  let (xs,t) ← expected "child" t
  let (ys,[]) ← expected "base" t | none
  pure ⟨p,q,a,b,xs,ys⟩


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
    Destructuring.Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,scanned scan,parsed,run.1⟩

end JsProof.Test262.RestSubclass
