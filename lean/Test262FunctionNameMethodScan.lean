import Test262FunctionNameMethodLex

/-! The finite template fillings are independently tokenized. An object
uses trailing commas. A class uses no comma. Setters receive exactly
one formal and getters receive none. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameMethod
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameProperty (Name methods symbols Spells)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

def Mode.tokens : Mode → List Lexeme
  | .regular => []
  | .generator => [.star]
  | .asyncFn => [.word "async"]
  | .getter => [.word "get"]
  | .setter => [.word "set"]

def Plan.leadTokens (p : Plan) : List Lexeme :=
  (if p.place = .staticSide then [Lexeme.word "static"] else []) ++ p.mode.tokens

def emits (s : Text) (xs : List Lexeme) := scan s = some (xs.map fun l => ⟨l,false⟩)

def Plan.Spelling (p : Plan) :=
  emits p.lead p.leadTokens ∧
  emits p.classHead (if p.place = .object then [] else [.word "class"]) ∧
  emits p.formal (if p.mode = .setter then [.word "v"] else []) ∧
  emits p.sep (if p.place = .object then [.comma] else [])

theorem spelling (p : Plan) : p.Spelling := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

def guardPrefix (s : String) : List Lexeme :=
  [.word "prefix",eqTest,.str (FunctionMetadata.ascii s),eitherTest,
    .word "prefix",eqTest,.str (FunctionMetadata.ascii ("static " ++ s))]

def head (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "testMethod",.lp,.word "prefix",.comma,
    .word "classPrefix",.eq,.str [],.comma,.word "prototype",.eq,.word "false",.rp,.lc,
    .word "var",.word "param",.eq,.lp] ts
  let t ← take (guardPrefix "set") t
  let t ← take [.rp,.word "?",.str [118],.colon,.str [],.semi,.word "var",.word "sep",
    .eq,.word "classPrefix",.word "?",.str [],.colon,.str [44],.semi,.word "var",
    .word "objOrClass",.eq,.word "eval",.lp] t
  let (s,t) ← FunctionNameFor.tagged t
  let _ ← template s
  take [.rp,.semi,.word "var",.word "target",.eq,.word "prototype",.word "?",
    .word "objOrClass",.dot,.word "prototype",.colon,.word "objOrClass",.semi] t

end JsProof.Test262.FunctionNameMethod
