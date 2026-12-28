import Test262EvalLexicalSequence

/-!
Require all statements and actual assertions including the constructor and exact string operand. The outer Script has no shadowing of eval, ReferenceError, assert or helper intrinsics. Both caller modes share the same outcomes for this grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalLexical
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open GeneratorMeta (World fn link hidden)
open EvalResult (Site Engine)
open LexicalInit (Store Chain reserve initialized install access)
open EvalStrictness (reference inherited ctor)

inductive Program where
  | initial (q : Request)
  | multiple (p : Sequence)
  deriving Lean.ToExpr

def lex := AsyncFromSync.lexAll

namespace Read

def helper := take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",
  .comma,.word "function",.lp,.rp,.lc]

def request : Reader Request := fun ts => do
  let direct := match ts with
    | ⟨.word "eval",_⟩ :: _ => true
    | _ => false
  let ts ← if direct then take [.word "eval",.lp] ts else
    take [.lp,.number 0,.comma,.word "eval",.rp,.lp] ts
  let (text,ts) ← textToken ts
  pure (⟨direct,text⟩,← take [.rp,.semi] ts)

def query : Reader Program := fun ts => do
  let (q,ts) ← request (← helper ts)
  pure (.initial q,← take [.rc,.rp,.semi] ts)

def check (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word name,.comma,
    .str (ascii "undefined"),.rp,.semi] ts
  take [.word name,.semi,.rc,.rp,.semi] (← helper ts)

def multiple : Reader Program := fun ts => do
  let (outer,ts) ← decl ts
  guard (outer.name = "outside")
  let (a,ts) ← request ts
  let (b,ts) ← request ts
  let (c,ts) ← request ts
  let (d,ts) ← request (← check "xNonStrict" ts)
  pure (.multiple ⟨outer,a,b,c,d⟩,← check "xStrict" ts)

def script : Reader Program := fun ts => query ts <|> multiple ts

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨t,tail⟩,parsed,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact parsed
    | cons => cases ok
  · intro ok
    exact repack ok rfl

def check : Program → Bool
  | .initial q => (noInit false q).isSome
  | .multiple p => (run false p).isSome

def Effects (caller : Bool) : Program → Prop
  | .initial q => ∃ e t, Premature caller q e t
  | .multiple p => ∃ t, Observed caller p t

theorem caller_independent (p : Sequence) (caller : Bool) : run false p = run caller p := rfl

theorem check_iff (caller : Bool) (p : Program) : check p = true ↔ Effects caller p := by
  cases p with
  | initial q =>
    rw [check,Effects]
    constructor
    · intro ok
      change (noInit caller q).isSome = true at ok
      cases h : noInit caller q with
      | none => rw [h] at ok; cases ok
      | some pair =>
        obtain ⟨e,t⟩ := pair
        exact ⟨e,t,noInit_iff.mp h⟩
    · rintro ⟨e,t,early⟩
      change (noInit caller q).isSome = true
      rw [noInit_iff.mpr early]
      rfl
  | multiple p =>
    rw [check,Effects,caller_independent p caller]
    constructor
    · intro ok
      cases h : run caller p with
      | none => rw [h] at ok; cases ok
      | some t => exact ⟨t,run_iff.mp h⟩
    · rintro ⟨t,observed⟩
      rw [run_iff.mpr observed]
      rfl

end JsProof.Test262.EvalLexical
