import Test262JSONStringEscapesLoop
import Test262JSONForwardAppendLex

/-! Template chunks allow unescaped printable ASCII and substitutions
of closed string expressions. Nested delimiters and tagged templates
are outside this reader. Only the initial object declaration may rely
on a line break instead of an explicit semicolon. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONStringEscapes
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open Values (Text)

def hole : Nat → List Char → Option (Input × List Char)
  | 0,_ | _+1,[] => none
  | _+1,'}'::cs => some ([],cs)
  | n+1,c::cs => do
    let (p,tail) ← Runtime.Lex.read false false c cs
    let (ts,rest) ← hole n tail
    match p with
    | .space _ => return (ts,rest)
    | .symbol t => return (t::ts,rest)

def chunks : Nat → List Char → Option (Input × List Char)
  | 0,_ => none
  | fuel+1,cs => do
    let (text,rest) ← JSONForwardAppend.chunk cs
    if let '$' :: '{' :: rest := rest then
      let (expression,rest) ← hole 1025 rest
      let (more,rest) ← chunks fuel rest
      return (.str text :: .word "#hole" :: (expression ++ (.word "#end" :: more)),rest)
    let marker :: rest := rest | none
    guard (marker.toNat = 96)
    return ([.str text,.word "#tail"],rest)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    if c.toNat = 96 then
      let (ts,rest) ← chunks 33 cs
      return ObjectBox.Scanner.emit line (.word "#template"::ts) (← scan fuel false rest)
    let (p,tail) ← Runtime.Lex.read false line c cs
    return p.emit line (← scan fuel p.after tail)

def lexAll (src : String) : JsProof.Result Tokens :=
  if src.utf8ByteSize ≤ 131072 then
    match scan (src.utf8ByteSize+1) false (bytes src) with
    | some ts => .ok ts
    | none => JsProof.reject "json" "unsupported JSON template"
  else JsProof.reject "json" "escape dictionary too large"

def separated : Tokens → Input
  | ⟨.rc,_⟩ :: ⟨.word "var",true⟩ :: ts => .rc :: .semi :: .word "var" :: separated ts
  | t :: ts => t.lexeme :: separated ts
  | [] => []

abbrev Env := List (String × Column)

def piece (env : Env) : Reader Piece
  | .str text :: ts => some (.literal text,ts)
  | .word name :: ts => do
    let (_,c) ← env.find? (fun kv => kv.1 == name)
    return (.column c,ts)
  | _ => none

def expression (env : Env) : Nat → Reader (List Piece)
  | 0,_ => none
  | n+1,ts => do
    let (first,rest) ← piece env ts
    if let .plus :: rest := rest then
      let (more,rest) ← expression env n rest
      return (first::more,rest)
    return ([first],rest)

def interpolation (env : Env) : Nat → Reader (List Piece)
  | 0,_ => none
  | _+1,.str raw :: .word "#tail" :: rest => some ([.literal raw],rest)
  | n+1,.str raw :: .word "#hole" :: ts => do
    let (parts,.word "#end" :: ts) ← expression env 65 ts | none
    let (more,tail) ← interpolation env n ts
    return (.literal raw :: (parts ++ more),tail)
  | _+1,_ => none

end JsProof.Test262.JSONStringEscapes
