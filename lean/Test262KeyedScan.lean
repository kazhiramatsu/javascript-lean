import Test262KeyedTable
import ObjectKeyedRecordLaws

/-!
Extend the ordinary Script scanner with generator, rest, spread and
increment tokens. The scanner distinguishes leading and trailing line
breaks. Raw UTF-8 in diagnostic literals is decoded by Text.quoted.
Reject Unicode line separators throughout, including in comments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedScan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Operation := Keyed.Op
open ObjectBox (World)
open CompoundAccess (plain)

abbrev Tokens := KeyedTable.Tokens

def safeLines : List Char → Bool
  | [] => true
  | a::rest =>
    match rest with
    | b::c::_ =>
      if a.toNat = 226 ∧ b.toNat = 128 ∧ (c.toNat = 168 ∨ c.toNat = 169) then false
      else safeLines rest
    | _ => true

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '*','*'::_ | '*','='::_ => none
  | '*',rest => some (.word "*",1,rest)
  | '.','.'::'.'::rest => some (.word "...",3,rest)
  | '+','+'::rest => some (.word "++",2,rest)
  | _,_ => DataViewNumericScan.atom line c cs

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
  if safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported Set method token"
  else reject "syntax" "unsupported Unicode line separator"

def operation : KeyedTable.Read.Reader Operation := fun t => do
  let (x,t) ← KeyedTable.Read.word t
  return (← Keyed.Op.parse x,t)

def postfixInc : Tokens → Option Tokens
  | ⟨.word "++",_,false⟩::ts => some ts
  | _ => none

theorem postfixInc_guard (pos : Nat) (t : Tokens) : postfixInc (⟨.word "++",pos,true⟩::t) = none := rfl
end JsProof.Test262.KeyedScan
