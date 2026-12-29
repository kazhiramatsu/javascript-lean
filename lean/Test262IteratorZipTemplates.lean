import Test262IteratorZipRead

/-!
Recognize a printable ASCII backtick segment as a single, unforgeable
token. A grammar must match the complete segment including substitutions
and delimiters. It cannot consume this token as an ordinary word or
string literal. No escapes or nested templates are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZip.Templates

def segment : List Char → Option (List Char × List Char)
  | [] => none
  | '`'::rest => some (['`'],rest)
  | c::cs => do
    guard (c != '\\' && c.toNat >= 32 && c.toNat < 127)
    let (text,rest) ← segment cs
    return (c::text,rest)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) := do
  if c = '`' then
    let (inside,rest) ← segment cs
    return (.word (String.ofList (c::inside)),inside.length+1,rest)
  IteratorZip.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported joint iterator token"
  else reject "syntax" "unsupported Unicode line separator"

end JsProof.Test262.IteratorZip.Templates
