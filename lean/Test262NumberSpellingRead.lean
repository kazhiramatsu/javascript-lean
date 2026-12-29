import Test262NumberSpellingChecks
import Test262NumericPrefixLex

/-!
The normal script lexer consumes comments, strings and punctuation. Decimal tokens use the checked decimal lexer on the entire numeric span. Preserve exponents through parsing and reject line terminators after the helper return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberSpelling
open JsProof.Values JsProof.Objects
open JsProof.Test262.Runtime (Input Lexeme)

inductive Item where
  | raw (kind : Lexeme)
  | numeric (coefficient : Nat) (exp10 : Int)
  deriving Repr, Lean.ToExpr

abbrev Tokens := List Item
abbrev Parser (A : Type) := Tokens → Option (A × Tokens)

def numeral (chars : Input) : Option Item := do
  let .ok [⟨kind,_,_⟩] := Lex.lexAll (String.ofList chars) | none
  match kind with
  | .decimal n => pure (.numeric n 0)
  | .fraction n e => pure (.numeric n e)
  | _ => none

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,afterReturn,c::cs => do
    if NumericPrefix.Read.numericStart c cs then
      let (digits,t) := NumericPrefix.Read.runChars cs
      guard (!t.head?.any idPart)
      let token ← numeral (c::digits)
      return token :: (← scan fuel false t)
    let (step,t) ← Runtime.Lex.read false false c cs
    match step with
    | .space line =>
      guard (!(afterReturn && line))
      scan fuel afterReturn t
    | .symbol l => pure (.raw l :: (← scan fuel (l == .word "return") t))

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | none => JsProof.reject "number-spelling" "unsupported token"
  | some ts => .ok ts

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | l::ls,.raw k::ts => if l = k then take ls ts else none
  | _,_ => none

def helper (ts : Tokens) :=
  take [.word "function",.word "dynaString",.lp,.word "s1",.comma,.word "s2",.rp,.lc,
    .word "return",.word "String",.lp,.word "s1",.rp,.plus,.word "String",.lp,
    .word "s2",.rp,.semi,.rc] ts

def argument : Parser Argument
  | .raw (.str x)::ts => some (.literal x,ts)
  | .raw (.word "dynaString")::.raw .lp::.raw (.str a)::.raw .comma::
      .raw (.str b)::.raw .rp::ts => some (.joined a b,ts)
  | _ => none

def invoke (ts : Tokens) : Option (Invocation × Tokens) := do
  let first::ts := ts | none
  let form ← match first with
    | .raw (.word "Number") => some Form.call
    | .raw .plus => some .plus
    | _ => none
  let (a,ts) ← argument (← take [.lp] ts)
  pure (⟨form,a⟩,← take [.rp] ts)

def signed (negative : Bool) : Parser Expected
  | .numeric c e::ts => some (.decimal negative c e,ts)
  | .raw (.word "Infinity")::ts => some (.infinity negative,ts)
  | _ => none

def expected : Parser Expected
  | .raw (.word "NaN")::ts => some (.nan,ts)
  | .raw (.word "Number")::.raw .dot::.raw (.word k)::ts => do
    let v ← match k with
      | "NEGATIVE_INFINITY" => some NumberSurface.Constant.negative
      | "POSITIVE_INFINITY" => some .positive
      | "NaN" => some .nan
      | _ => none
    pure (.property v,ts)
  | .raw .minus::ts => signed true ts
  | ts => do
    if let some (q,t) := invoke ts then return (.invoke q,t)
    signed false ts

def message : Parser Message
  | .raw .comma::.raw (.str m)::.raw .plus::.raw .lp::ts => do
    let (q,ts) ← invoke ts
    pure (.append m q,← take [.rp] ts)
  | .raw .comma::.raw (.str _)::ts => some (.plain,ts)
  | ts => some (.plain,ts)

def check (ts : Tokens) : Option (Check × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (lhs,ts) ← invoke ts
  let (rhs,ts) ← expected (← take [.comma] ts)
  let (msg,ts) ← message ts
  pure (⟨lhs,rhs,msg⟩,← take [.rp,.semi] ts)

def checks : Nat → Tokens → Option (List Check)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,ts) ← check ts
    pure (q::(← checks n ts))

def parse (ts : Tokens) : Option Program := do
  let intro := helper ts
  let (head,rest) ← check (intro.getD ts)
  pure ⟨intro.isSome,head::(← checks 24 rest)⟩

end JsProof.Test262.NumberSpelling
