import Test262IntlDurationPatternSyntax

/-!
Accept one loop comparison punctuation and a fixed set of message templates. Markers cannot be typed as identifier tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPatternParts
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens

structure Program where
  zip : Bool
  base : IntlDurationPattern.Program
  deriving Repr, Lean.ToExpr

def messages : List (String × String) :=
  [("#expected","${message}: expected is Array`"),("#actual","${message}: actual is Array`"),
   ("#length","${message}: length`"),("#type","type for entry ${i}`"),
   ("#value","value for entry ${i}`"),("#unit","unit for entry ${i}`"),
   ("#basic","Using style : default`"),("#style","Using style : ${style}`")]

def scan (templates : List (String × String)) : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    let (k,rest) ← templates.findSome? (fun m => do
      return (m.1,← IntlDurationPower.consume (bytes m.2) cs))
    return ⟨.word k,line⟩::(← scan templates n false rest)
  | n+1,line,'<'::cs => do
    guard (cs.head? != some '!')
    return ⟨.word "#lt",line⟩::(← scan templates n false cs)
  | n+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    return p.emit line (← scan templates n p.after t)

def lexWith (labels : List (String × String)) (s : String) : Result Tokens :=
  if s.utf8ByteSize > 8192 then reject "syntax" "large duration comparison" else
  match scan labels (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported duration comparison token"
  | some ts => .ok ts

def lexAll := lexWith messages
end JsProof.Test262.IntlDurationPatternParts
