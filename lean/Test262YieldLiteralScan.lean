import Test262YieldLiteralValue
import Test262KeyedScan
import Test262RegExpScan

/-!
Restricted InputElementRegExp and template lexical goals. A slash
can introduce a literal only after yield without a LineTerminator.
Template spans are raw ASCII digits. The first substitution must be a
bare yield, and the second a single digit. Reject any escapes, nesting
or comments inside the template rather than approximating their TV.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldLiteral
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Lex.Tokens

def templateToken (cs : List Char) : Option (Lex.Kind × Nat × List Char) := do
  let part := cs.takeWhile fun c => c != '`'
  let '`'::tail := cs.dropWhile fun c => c != '`' | none
  guard (part.all fun c => c.toNat < 128)
  return (.word (String.ofList ('`'::part ++ ['`'])),part.length+2,tail)

def atom (rev : Tokens) (line : Bool) (c : Char) (cs : List Char) :=
  match c,line,rev with
  | '/',false,⟨.word "yield",_,_⟩::_ => RegExpScan.token [] cs
  | '`',_,⟨.gt,_,_⟩::_ => templateToken cs
  | '/',_,_ | '`',_,_ => none
  | _,_,_ => KeyedScan.atom line c cs

theorem separated (ts : Tokens) (cs : List Char) : atom ts true '/' cs = none := by
  rfl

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
    let (kind,width,tail) ← atom rev line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported yield literal token"
  else reject "syntax" "unsupported Unicode line separator"


namespace Read

def span (xs : List Char) := (xs.takeWhile digit).map Char.toNat

def substitution (xs : List Char) : Option (List Char) := do
  let '$'::'{'::more := xs.dropWhile digit | none
  return more.dropWhile whitespace

def template (s : String) : Option Template := do
  let '`'::head := bytes s | none
  let 'y'::'i'::'e'::'l'::'d'::tail ← substitution head | none
  let '}'::middle := tail.dropWhile whitespace | none
  let c::tail ← substitution middle | none
  guard (digit c)
  let '}'::last := tail.dropWhile whitespace | none
  let ['`'] := last.dropWhile digit | none
  return ⟨span head,span middle,c.toNat-48,span last⟩

def regexp (s : String) : Option Test262.RegExpContext.Literal := do
  let '/'::xs := bytes s | none
  let body := xs.takeWhile Char.isAlpha
  guard (!body.isEmpty)
  let '/'::flags := xs.dropWhile Char.isAlpha | none
  guard (flags.isEmpty || decide (flags = ['i']))
  Test262.RegExpContext.literal s
end Read
end JsProof.Test262.YieldLiteral
