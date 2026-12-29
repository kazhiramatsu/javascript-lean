import Test262ArraySparseExitRead

/-!
Template syntax is confined to one explicit String(pk) substitution.
The token includes the opening backtick so an identifier or string
literal cannot be reinterpreted as a template. Strictly recognize a
long, inert compareArray message without constructing its text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)

abbrev Tokens := Lex.Tokens

def template : List Char → Option (List Char × List Char)
  | '$'::'{'::'S'::'t'::'r'::'i'::'n'::'g'::'('::'p'::'k'::')'::'}'::'`'::rest =>
    some ([],rest)
  | c::cs => do
    guard (c.isAlpha || c == ':' || c == '.' || c == '[' || c == ']')
    let (label,rest) ← template cs
    return (c::label,rest)
  | [] => none

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '`',rest => do
    let (s,t) ← template rest
    return (.word (String.ofList ('`'::s)),s.length+15,t)
  | '*','*'::rest => some (.word "**",2,rest)
  | '|','|'::rest => some (.word "||",2,rest)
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

def lexAll (s : String) : Option Tokens := do
  let cs := bytes s
  guard (KeyedScan.safeLines cs)
  scan 0 false [] s.utf8ByteSize cs

def label : List Char → Bool
  | '\''::')'::';'::rest => rest.all whitespace
  | '\\'::'n'::cs => label cs
  | c::cs => c != '\'' && c != '\\' && 32 ≤ c.toNat && c.toNat ≤ 126 && label cs
  | [] => false

def lastLine (s : String) :=
  match bytes s with
  | ']'::','::' '::'\''::cs => label cs
  | _ => false

namespace Read

def returned : Tokens → Option Tokens
  | ⟨.word "return",_,_⟩::t@(⟨_,_,false⟩::_) => some t
  | _ => none

def push (label : String) : Parts :=
  [.word "traps",.dot,.word "push",.lp,.word ("`" ++ label),.rp,.semi]

def list := [KeyedTable.Read.Atom.word "assert",.dot,.word "compareArray",.lp,
    .word "traps",.comma,.lb]

def logs : Reader Text := fun t => do
  let (v,t) ← text t
  return (v,← take [.comma] t)

def endLog : Tokens → Option Unit
  | [⟨.rb,_,_⟩,⟨.rp,_,_⟩,⟨.semi,_,_⟩] => some ()
  | _ => none

end Read
end JsProof.Test262.ArraySparseProxy
