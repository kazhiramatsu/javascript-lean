import Test262IntlDurationPowerRead

/-!
Date/time numeric boundaries. The extra numeric spellings include only
valid literals, kept distinct as Number, BigInt or exponent forms. A backtick
must match a closed diagnostic template over an initialized variable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTime
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlDurationPower (template consume)

abbrev Tokens := Runtime.Tokens

def extraNumbers : List String := [
  "1e3","1e6","1e9","9007199254740992_000","9007199254740992_000_000",
  "9007199254740992_000_000_000","4503599627370497_000","4503599627370495_000000",
  "0n","1n","60n","3600n","86400n","1_000n","1_000_000n","1_000_000_000n","999_999_999n"]

def setting (name : String) (valid : Bool) (cs : List Char) : Option (Lexeme × List Char) := do
  let label := "Duration \"$" ++ "{JSON.stringify(" ++ name ++ ")}\" " ++
    (if valid then "doesn't throw" else "throws") ++ "`"
  return (.word ("#" ++ name),← consume (bytes label) cs)

def title (cs : List Char) : Option (Lexeme × List Char) :=
  template true true cs <|> template true false cs <|>
    template false true cs <|> template false false cs <|>
    setting "maxDuration" true cs <|> setting "minDuration" true cs <|>
    setting "tooLargeDuration" false cs <|> setting "tooSmallDuration" false cs <|>
    setting "duration" true cs

def read (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) := do
  match c,cs with
  | '/','/'::_ | '/','*'::_ => Runtime.Lex.read false line c cs
  | '/','='::_ | '<','!'::_ => none
  | '/',_ => return (.symbol (.word "#/"),cs)
  | '%',_ => return (.symbol (.word "#%"),cs)
  | '?',_ => return (.symbol (.word "#?"),cs)
  | '<','='::rest => return (.symbol (.word "#<="),rest)
  | '<',_ => return (.symbol (.word "#<"),cs)
  | '-','='::rest => return (.symbol (.word "#-="),rest)
  | '.','.'::'.'::rest => return (.symbol (.word "#..."),rest)
  | _,_ =>
    if digit c then
      let suffix := cs.takeWhile idPart
      let rest := cs.dropWhile idPart
      let key := String.ofList (c::suffix)
      if extraNumbers.any (fun s => s == key) then
        guard (rest.head? != some '.')
        return (.symbol (.word ("#" ++ key)),rest)
    Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'`'::cs => do
    let (m,rest) ← title cs
    return ⟨m,line⟩::(← scan fuel false rest)
  | fuel+1,line,c::cs => do
    let (p,t) ← read line c cs
    return p.emit line (← scan fuel p.after t)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 16384 then reject "syntax" "large duration time script" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported duration time token"
  | some ts => .ok ts
end JsProof.Test262.IntlDurationTime
