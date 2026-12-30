import Test262RuntimeLex

/-!
Keep Runtime line boundaries. Additional punctuation and only the exact side-effect-free template expressions used in the comparison helper receive tokens that ordinary identifiers cannot produce. Keep the arrow, return and yield restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateFraction
open Values


open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | x::xs,⟨y,_⟩::ts => if x = y then take xs ts else none
  | _,_ => none

def arrow : Tokens → Option Tokens
  | ⟨.arrow,false⟩::ts => some ts
  | _ => none

inductive Term where
  | zero (negative : Bool)
  | tenth (negative : Bool) (digit : Nat)
  | minimum (negative : Bool)
  deriving Repr,Lean.ToExpr

def Term.valid : Term → Bool
  | .tenth _ d => decide (d < 10)
  | _ => true



def consume : List Char → List Char → Option (List Char)
  | [],cs => some cs
  | _::_,[] => none
  | a::as',b::bs => if a = b then consume as' bs else none

def template (message : Bool) (key : String) :=
  "`" ++ (if message then "${message}: " else "") ++ key ++ " for entry ${i}`"

def extra (s : String) (all : List Char) : Option (Runtime.Lex.Part × List Char) := do
  let t ← consume (bytes s) all
  return (.symbol (.word s),t)

def next (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  if c = '<' then some (.symbol (.word "<"),cs)
  else if c = '`' then
    let all := c::cs
    extra (template true "type") all <|> extra (template true "value") all <|>
      extra (template true "source") all <|> extra (template false "type") all <|>
      extra (template false "value") all
  else Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (p,rest) ← next line c cs
    match p with
    | .space line' => scan fuel line' rest
    | .symbol k => return ⟨k,line⟩ :: (← scan fuel false rest)

def lexAll (body : String) : Result Tokens :=
  match scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported date fraction token"

def immediate (want : List Lexeme) (ts : Tokens) : Option Tokens :=
  match ts with
  | ⟨_,false⟩::_ => take want ts
  | _ => none

def mapping (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "formatAsString",.lp,.word "dtf",.comma,.word "time",.rp,
    .lc,.word "return"] ts
  let t ← immediate [.word "dtf",.dot,.word "formatToParts",.lp,.word "time",.rp,.dot,.word "map",
    .lp,.word "part"] t
  take [.word "part",.dot,.word "value",.rp,.dot,.word "join",.lp,.str [],.rp,.semi,.rc] (← arrow t)

def comparison (message : Bool) (key : String) :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word "actualEntry",.dot,.word key,.comma,
    .word "expectedEntry",.dot,.word key,.comma,.word (template message key),.rp,.semi]

def zip (message : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.star,.word "zip",.lp,.word "a",.comma,.word "b",.rp,.lc,
    .word "assert",.dot,.word "sameValue",.lp,.word "a",.dot,.word "length",.comma,
    .word "b",.dot,.word "length",.rp,.semi,.word "for",.lp,.word "let",.word "i",.eq,
    .number 0,.semi,.word "i",.word "<",.word "a",.dot,.word "length",.semi,.increment,
    .word "i",.rp,.lc,.word "yield"] ts
  let t ← immediate [.lb,.word "i",.comma,.word "a",.lb,.word "i",.rb,.comma,.word "b",.lb,
    .word "i",.rb,.rb,.semi,.rc,.rc,.word "function",.word "compare",.lp,.word "actual",
    .comma,.word "expected"] t
  let t ← if message then take [.comma,.word "message"] t else some t
  let t ← take [.rp,.lc,.word "for",.lp,.word "const",.lb,.word "i",.comma,.word "actualEntry",
    .comma,.word "expectedEntry",.rb,.word "of",.word "zip",.lp,.word "actual",.comma,
    .word "expected",.rp,.rp,.lc] t
  let t ← comparison message "type" t
  let t ← comparison message "value" t
  let t ← if message then comparison true "source" t else some t
  take [.rc,.rc] t

end JsProof.Test262.IntlDateFraction
