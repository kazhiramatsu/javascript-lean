import Test262IteratorStreamSyntax

/-!
Read a resizable buffer with two length-tracking views. Each
piece ends at a grammar boundary. Only a complete sequence of
pieces denotes a script. The source labels are inert strings
except for reads of the intrinsic constructor names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader datum)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorStream.lexAll

structure Program where
  bound : Nat
  tracked : List Datum
  checks : List Datum
  deletes : List Datum
  original : List Datum
  key : Text
  inHoles : Bool
  ordinary : List Datum
  deriving Lean.ToExpr

inductive Piece where
  | probe (bound : Nat)
  | loop | length | resizing
  | afterView (items : List Datum)
  | freeze | handler
  | spy (checks deletes holes : List Datum) (k : Text) (present : Bool)
  | make | locking
  | afterOrdinary (items : List Datum)
  deriving Lean.ToExpr

namespace Read
local infixr:65 " +++ " => List.append

def eq3 : Tokens → Option Tokens
  | ⟨.equal true false,_,_⟩::t => some t
  | _ => none

def returned : Tokens → Option Tokens
  | ⟨.word "return",_,_⟩::t@(⟨_,_,false⟩::_) => some t
  | _ => none

def bind (x : String) : Parts := [.word "var",.word x,.eq]
def member (x y : String) : Parts := [.word x,.dot,.word y]
def call (x y : String) : Parts := member x y +++ [.lp]
def close : Parts := [.rp,.semi]
def block (name : String) : Parts :=
  [.word "if",.lp,.word "typeof",.word name,.word "!==",.str (ascii "undefined"),.rp,.lc]
def resize (n : Nat) : Parts := call "ab" "resize" +++ [.decimal n] +++ close
def scale (n : Nat) : Parts := call "ab" "resize" +++ member "ctor" "BYTES_PER_ELEMENT" +++
  [.word "*",.decimal n] +++ close

def assignment (name : String) (i n : Nat) : Parts :=
  [.word name,.lb,.decimal i,.rb,.eq,.decimal n,.semi]

def writes (name : String) : Parts := assignment name 0 2 +++ assignment name 1 1
def borrowed : Parts := member "Array" "prototype" +++ [.dot] +++ call "sort" "call"
def comparing : Parts := [.word "function",.lp,.word "a",.comma,.word "b",.rp,.lc]
def raising : Parts := call "assert" "throws" +++
  [.word "TypeError",.comma,.word "function",.lp,.rp,.lc]
def error : Parts := [.word "throw",.word "new",.word "Test262Error",.lp]
def define (name k : String) : Parts := call "Object" "defineProperty" +++
  [.word name,.comma,.str (ascii k),.comma,.lc]

def compareEnd (t : Tokens) : Option Tokens := do
  take [.word "a",.minus,.word "b",.semi,.rc,.rp,.semi,.rc,.comma] (← returned t)

def probe (t : Tokens) : Option Piece := do
  let t ← take (block "ArrayBuffer" +++ bind "ab" +++
    [.word "new",.word "ArrayBuffer",.lp,.decimal 0,.comma,.lc,
      .word "maxByteLength",.colon]) t
  let ⟨.decimal n,_,_⟩::t := t | none
  let t ← take ([.rc,.rp,.semi] +++ bind "testable" +++
    [.word "false",.semi,.word "try",.lc]) t
  let t ← take (resize 2 +++ resize 1 +++ [.word "testable",.eq] +++ member "ab" "byteLength") t
  let [] ← take [.decimal 1,.semi,.rc,.word "catch",.lp,.word "err",.rp,.lc,.rc]
    (← eq3 t) | none
  return .probe n

def loop (t : Tokens) : Option Piece := do
  let t ← take ([.word "if",.lp,.word "testable",.rp,.lc] +++ bind "ctors" +++
    [.lb,.word "Uint8Array",.comma,.word "Uint32Array",.rb,.semi,.word "for",.lp]) t
  let t ← take (bind "i" +++ [.decimal 0,.semi,.word "i",.word "<"] +++
    member "ctors" "length" +++ [.semi,.word "i"]) t
  let ⟨.word "++",_,false⟩::t := t | none
  let t ← take ([.rp,.lc] +++ bind "ctor" +++ [.word "ctors",.lb,.word "i",.rb,.semi]) t
  let (_,t) ← text (← take (bind "label" +++ member "ctor" "name" +++ [.plus]) t)
  let t ← take ([.semi] +++ scale 2 +++ bind "ta" +++ [.word "new",.word "ctor",.lp,
    .word "ab",.rp,.semi]) t
  let [] ← take (writes "ta") t | none
  return .loop

def length (t : Tokens) : Option Piece := do
  let t ← returned (← take (define "ta" "length" +++ [.word "get",.lp,.rp,.lc]) t)
  let t ← take [.decimal 4,.semi,.rc,.comma,.word "set",.lp,.word "v",.rp,.lc] t
  let (_,t) ← text (← take (error +++ member "ctor" "name" +++ [.plus]) t)
  let [] ← take [.rp,.semi,.rc,.rc,.rp,.semi] t | none
  return .length

def resizing (t : Tokens) : Option Piece := do
  let t ← take (raising +++ borrowed +++ [.word "ta",.comma] +++ comparing) t
  let t ← compareEnd (← take (scale 4) t)
  let [] ← take [.word "label",.rp,.semi] t | none
  return .resizing

end Read
end JsProof.Test262.ArraySortDelete
