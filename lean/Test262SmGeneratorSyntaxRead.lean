import Test262SmGeneratorSyntaxForm

/-!
The helper's alias invokes indirect eval in the global environment. The constructor wraps the body in line feeds. Both goals accept just one complete declaration in the string. The outer grammar tracks all leading, intervening and trailing forms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorSyntax
open Values (Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish numberToken textToken)
open GeneratorMeta (unpack repack)

inductive Mode where
  | constructor | indirect
  deriving Repr, Lean.ToExpr

def prepared : Mode → Text → Text
  | .constructor,s => 10 :: (s ++ [10])
  | .indirect,s => s

def classify (mode : Mode) (s : Text) : Option Fault := do
  let ts ← rescan (prepared mode s)
  let (f,[]) ← functionForm .declaration ts | none
  diagnose .declaration f

def Malformed (mode : Mode) (s : Text) :=
  ∃ ts f r, Recovered (prepared mode s) ts ∧ rescan (prepared mode s) = some ts ∧
    functionForm .declaration ts = some (f,[]) ∧ diagnose .declaration f = some r

def invalid (mode : Mode) (s : Text) := (classify mode s).isSome

theorem invalid_iff {mode s} : invalid mode s = true ↔ Malformed mode s := by
  constructor
  · intro ok
    unfold invalid classify at ok
    cases e : rescan (prepared mode s) with
    | none => rw [e] at ok;cases ok
    | some ts =>
      rw [e] at ok
      change (functionForm .declaration ts >>= _).isSome = true at ok
      cases read : functionForm .declaration ts with
      | none => rw [read] at ok;cases ok
      | some pair =>
        obtain ⟨f,tail⟩ := pair
        rw [read] at ok
        cases tail with
        | cons => cases ok
        | nil =>
          change (diagnose .declaration f).isSome = true at ok
          cases why : diagnose .declaration f with
          | none => rw [why] at ok;cases ok
          | some r => exact ⟨ts,f,r,recovered e,e,read,why⟩
  · rintro ⟨ts,f,r,_,seen,read,why⟩
    have e : classify mode s = some r := repack seen (repack read why)
    rw [invalid,e];rfl

inductive Event where
  | define (pos : Position) (form : Form)
  | objectKey (n : Nat)
  | probe (mode : Mode) (s : Text)
  | next (line : Bool) (n : Nat)
  deriving Lean.ToExpr, Repr

abbrev Program := List Event

def item (ts : Tokens) : Option (Event × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",
      .comma,.lp,.rp] ts then
    let (s,t) ← textToken (← take [.arrow,.word "Function",.lp] (← tight t))
    return (.probe .constructor s,← finish (← take [.rp,.rp] t))
  if let some t := take [.word "assertSyntaxError",.lp] ts then
    let (s,t) ← textToken t
    return (.probe .indirect s,← finish (← take [.rp] t))
  if let some t := take [.word "assertIteratorNext",.lp,.word "function",.star,.lp,
      .rp,.lc,.word "yield"] ts then
    let ⟨.number n,line⟩::t := t | none
    let t ← take [.rc,.lp,.rp,.comma,.word "undefined",.rp] t
    return (.next line n,← finish t)
  if let some t := take [.lp,.lc,.word "yield",.colon] ts then
    let (n,t) ← numberToken t
    return (.objectKey n,← finish (← take [.rc,.rp] t))
  if let some t := take [.lp] ts then
    let (f,t) ← functionForm .expression t
    return (.define .expression f,← finish (← take [.rp] t))
  let (f,t) ← functionForm .declaration ts
  pure (.define .declaration f,t)

def items : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (v,t) ← item ts
    pure (v::(← items n t))

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "function",.word "assertSyntaxError",.lp,.word "str",.rp,.lc,
    .word "var",.word "msg",.semi,.word "var",.word "evil",.eq,.word "eval",.semi,
    .word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,
    .word "function",.lp,.rp,.lc,.word "evil",.lp,.word "str",.rp,.semi,.rc,.rp,.semi,.rc] ts
  items 96 t

end JsProof.Test262.SmGeneratorSyntax
