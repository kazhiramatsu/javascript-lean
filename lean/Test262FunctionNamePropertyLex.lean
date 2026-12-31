import Test262FunctionNamePropertyProto

/-! Honor the entire source, including the distinction between the
pattern token /a/ and a literal string. Only a bracketed property key
or a method-name argument can consume the pattern token. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameProperty
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

def token : Lexeme := .word "#regexp-a"
def readTemplate : Input → Option (Text × Input)
  | [] => none
  | '`'::t => some ([],t)
  | '/'::'a'::'/'::t => do
    let (s,u) ← readTemplate t
    return (47::97::47::s,u)
  | c::t => do
    guard (c = '\n' ∨ c = '\t' ∨ (32 ≤ c.toNat ∧ c.toNat < 127 ∧ c ≠ '\\' ∧ c ≠ '/'))
    let (s,u) ← readTemplate t
    return (c.toNat::s,u)

def piece (line : Bool) (c : Char) (cs : Input) :
    Option (JsProof.Test262.Runtime.Lex.Part × Input) :=
  match c,cs with
  | '/', 'a'::'/'::t => some (.symbol token,t)
  | '`',_ => do
    let (s,t) ← readTemplate cs
    return (.symbol (.str (FunctionNameFor.marker::s)),t)
  | _,_ => FunctionNameFor.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev plain := FunctionNameFor.plain
def lexAll (s : String) : JsProof.Result Tokens :=
  if plain s then SmScanner.lex scheme s else JsProof.reject "functionNameProperty" "escape"

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := by rw [lexAll,ite_eq_left spelling,ok]

def Name.value : Name → List Lexeme
  | .prop => [.str (FunctionMetadata.ascii "prop")]
  | .literal => [.str (FunctionMetadata.ascii "literal")]
  | .empty => [.str []]
  | .five => [.number 5]
  | .point => [.tenths 0 4]
  | .iterator => [.word "Symbol",.dot,.word "iterator"]
  | .foo => [.word "fooSymbol"]
  | .hollow => [.word "emptySymbol"]
  | .unseen => [.word "undefSymbol"]
  | .pattern => [token]

def Name.access : Name → List Lexeme
  | .prop => [.dot,.word "prop"]
  | k => [.lb] ++ k.value ++ [.rb]

def Name.definition : Name → List Lexeme
  | .prop => [.word "prop"]
  | .literal => Name.literal.value
  | .empty => Name.empty.value
  | .five => Name.five.value
  | .point => Name.point.value
  | k => k.access

def preamble (ts : Tokens) : Option Tokens := do
  let t ← FunctionNameAssignment.symbol "fooSymbol" [.str [102,111,111]] ts
  let t ← FunctionNameAssignment.symbol "emptySymbol" [.str []] t
  FunctionNameAssignment.symbol "undefSymbol" [] t

end JsProof.Test262.FunctionNameProperty
