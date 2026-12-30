import Test262RegExpArrowScan

/-! Only adjacent operators can form +=, ++, || and =>. The physical
reader rejects any split inside an expression. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringPaddingLoopScan
open StringLiteralScan (compatible)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '%',_ => some (.word "%",1,cs)
  | '<',_ => some (.word "<",1,cs)
  | '|','|'::tail => some (.word "||",2,tail)
  | '+','='::tail => some (.word "+=",2,tail)
  | '+','+'::tail => some (.question,2,tail)
  | '=','>'::tail => some (.word "=>",2,tail)
  | _,_ => DataViewNumericScan.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Lex.Tokens) : Nat → List Char → Option Lex.Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩ :: rev) n tail

def initial (n : Nat) (s : String) : Option Lex.Tokens := do
  let cs := bytes s
  guard (compatible cs)
  scan 0 false [] n cs

end JsProof.Test262.StringPaddingLoopScan
