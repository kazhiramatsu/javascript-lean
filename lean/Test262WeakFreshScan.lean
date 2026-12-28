import Test262WeakLife

/-!
The two diagnostic templates in a loop body each contain a single
identifier, either alone or as String's only argument. Their scanner
tokens are outside the alphabet of ordinary identifiers. Text never
disappears from a quoted string or comment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakFresh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WeakLife (Brand Operand proto eval)
open KeyedTable (State verifyRead)
open Weak (Action Frame)
open ObjectBox (World)
open CompoundAccess (plain)

abbrev Tokens := WeakLife.Tokens

def plainChar (c : Char) :=
  32 ≤ c.toNat && c.toNat < 127 && c != '$' && c != '\u0060' && c != '\\'

def mark (convert : Bool) (name : String) :=
  (if convert then "#text/" else "#value/") ++ name

def template (cs : List Char) : Option (Lex.Kind × Nat × List Char) := do
  let '$'::'{'::cs' := cs.dropWhile plainChar | none
  let (convert,rest) := match cs' with
    | 'S'::'t'::'r'::'i'::'n'::'g'::'('::rest => (true,rest)
    | _ => (false,cs')
  let name := String.ofList (rest.takeWhile idPart)
  guard (Realm.available name)
  let rest := rest.dropWhile idPart
  let rest ← if convert then
    match rest with
    | ')'::rest => some rest
    | _ => none
    else some rest
  let '}'::rest := rest | none
  let '\u0060'::tail := rest.dropWhile plainChar | none
  return (.word (mark convert name),1 + cs.length - tail.length,tail)

def atom (line : Bool) (c : Char) (cs : List Char) :=
  if c = '\u0060' then template cs else DataViewNumericScan.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _,[] => some rev.reverse
  | 0,_ => none
  | n+1,'/'::'/'::cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1,'/'::'*'::cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1,c::cs => do
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if cs.all (fun c => c.toNat < 128) then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported weak enumeration token"
  else reject "syntax" "non-ASCII source"
end JsProof.Test262.WeakFresh
