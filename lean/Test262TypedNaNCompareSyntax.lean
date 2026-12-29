import Test262TypedChangeInvalidSyntax

/-!
Match only the two diagnostic template grammars, including the escaped
backticks and the two ordinary variable interpolations. A substitution
with an effect cannot be ignored even after a successful comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCompare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take Reader)
open TypedCallback.Read (binding nat)
open Assignments (ascii)
open TypedChangeInvalid (template)
abbrev Tokens := Lex.Tokens

inductive Method where
  | fill | define | assign
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  method : Method
  size : Nat
  deriving Repr, Lean.ToExpr

def Method.width : Method → Nat
  | .fill => 3
  | _ => 1

def message (brackets : Bool) (obj : String) : String :=
  if brackets then
    "`The result of \\`(" ++ obj ++ "[i] !== " ++ obj ++ "[i])\\` is true (${precision} precision)`"
  else "`" ++ obj ++ " (index=${idx}) produces a valid NaN (${precision} precision)`"

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '`',_ => template (message false "samples") (c::cs) <|>
       template (message false "controls") (c::cs) <|>
       template (message true "samples") (c::cs) <|>
       template (message true "controls") (c::cs)
  | '!', '='::'='::tail => some (.word "!==",3,tail)
  | '<',_ => some (.word "<",1,cs)
  | _,_ => KeyedScan.atom line c cs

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
    | none => reject "syntax" "unsupported floating comparison token"
  else reject "syntax" "unsupported Unicode line separator"
end JsProof.Test262.TypedNaNCompare
