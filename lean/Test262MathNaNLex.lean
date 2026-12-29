import Test262NumberSpellingExponent
import Test262NumericPrefixLex
import Test262Source

/-!
Whole decimal spans are checked with the Test262 decimal lexer. Preserve line breaks through comments because assignments use automatic semicolon insertion and postfix increments are restricted. The added relational and division tokens occur only in the admitted expression contexts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathNaN
open JsProof.Values JsProof.Objects
open JsProof.Test262.Runtime (Input Lexeme)

inductive Mark where
  | raw (token : Lexeme)
  | fraction (coefficient : Nat) (exp10 : Int)
  | less | lessEqual | greaterEqual | decrement | divide | either
  deriving Repr, Lean.ToExpr

structure Token where
  mark : Mark
  line : Bool
  deriving Repr, Lean.ToExpr

abbrev Tokens := List Token

namespace Read

abbrev Reader (A : Type) := Tokens → Option (A × Tokens)
abbrev Words := List Lexeme

def numeric (c : Char) (cs : Input) : Option (Mark × Input) := do
  let (digits,t) := NumericPrefix.Read.runChars cs
  guard (!t.head?.any idPart)
  let .ok [⟨kind,_,_⟩] := Lex.lexAll (String.ofList (c::digits)) | none
  match kind with
  | .decimal n => pure (.raw (.number n),t)
  | .fraction c e => pure (.fraction c e,t)
  | _ => none

def item (line : Bool) (c : Char) (cs : Input) : Option (Option Mark × Bool × Input) := do
  if NumericPrefix.Read.numericStart c cs then
    let (v,tail) ← numeric c cs
    return (some v,false,tail)
  match c,cs with
  | '<','!'::'-'::'-'::_ => none
  | '<','='::tail => pure (some .lessEqual,false,tail)
  | '<',tail => pure (some .less,false,tail)
  | '>','='::tail => pure (some .greaterEqual,false,tail)
  | '-','-'::'>'::_ => none
  | '-','-'::tail => pure (some .decrement,false,tail)
  | '|','|'::'='::_ => none
  | '|','|'::tail => pure (some .either,false,tail)
  | '/',x::tail =>
    if x = '/' ∨ x = '*' then do
      let (.space after,t) ← Runtime.Lex.read false line c cs | none
      pure (none,after,t)
    else if x = '=' then none
    else pure (some .divide,false,x::tail)
  | _,_ => do
    let (part,tail) ← Runtime.Lex.read false line c cs
    match part with
    | .space after => pure (none,after,tail)
    | .symbol l => pure (some (.raw l),false,tail)

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (m,next,t) ← item line c cs
    let tail ← scan n next t
    match m with
    | none => pure tail
    | some mark => pure (⟨mark,line⟩::tail)

def take : Words → Tokens → Option Tokens
  | [],ts => some ts
  | l::ls,⟨.raw k,_⟩::ts => if l = k then take ls ts else none
  | _,_ => none

def sign : Tokens → Bool × Tokens
  | ⟨.raw .minus,_⟩::t => (true,t)
  | ⟨.raw .plus,_⟩::t => (false,t)
  | t => (false,t)

def scalar (ts : Tokens) : Option (Number × Tokens) := do
  let (negative,t) := sign ts
  match t with
  | ⟨.raw (.word "Infinity"),_⟩::r => pure (NumberSpelling.exceptional negative,r)
  | ⟨.raw (.word "NaN"),_⟩::r => pure (.nan,r)
  | ⟨.raw (.number n),_⟩::r => pure (← NumberSpelling.fromParts negative n 0,r)
  | ⟨.fraction c e,_⟩::r => pure (← NumberSpelling.fromParts negative c e,r)
  | _ => none

def assertion : Words := [.word "assert",.dot,.word "sameValue",.lp]

def advance (name : String) (ts : Tokens) : Option Tokens := do
  let ⟨.raw .increment,false⟩::t ← take [.word name] ts | none
  take [.rp,.lc] t

def arrayDecl (name : String) :=
  take [.word "var",.word name,.eq,.word "new",.word "Array",.lp,.rp,.semi]

def write (name : String) (i : Nat) (ts : Tokens) : Option (Number × Tokens) := do
  let (n,t) ← scalar (← take [.word name,.lb,.number i,.rb,.eq] ts)
  if let some t := take [.semi] t then return (n,t)
  let ⟨.raw (.word _),true⟩::_ := t | none
  return (n,t)

end Read

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Read.scan (cs.length + 1) false cs with
  | some ts => .ok ts
  | none => reject "math-source" "unsupported tokens"

end JsProof.Test262.MathNaN
