import Test262IteratorStreamSyntax

/-!
A finite set of closed template productions extends the base
lexer. The syntax of the interpolation is verified literally and its
value is computed using the evaluated bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorNames
abbrev Tokens := Lex.Tokens
def nameToken := "\u0060thenable_\u0024{ix}\u0060"
def callToken := "\u0060call \u0024{thenableName}.then\u0060"

namespace Templates
def matchToken (cs : List Char) : List String → Option (Lex.Kind × Nat × List Char)
  | [] => none
  | tag::more =>
    let chars := bytes tag
    if chars.isPrefixOf cs then some (.word tag,chars.length,cs.drop chars.length)
    else matchToken cs more

def atom (options : List String) (line : Bool) (c : Char) (cs : List Char) :
    Option (Lex.Kind × Nat × List Char) :=
  if c.toNat = 96 then matchToken (c::cs) options
  else IteratorStream.punctuation line c cs

def scan (options : List String) (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan options next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan options (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan options (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom options line c cs
    scan options (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (options : List String) (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan options 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported async factory token"
  else reject "syntax" "unsupported Unicode line separator"


end Templates

def lexAll := Templates.lexAll [nameToken,callToken]
theorem reserved : identifier nameToken = false ∧ identifier callToken = false := ⟨rfl,rfl⟩
end JsProof.Test262.AsyncIteratorNames
