import Test262StringSplitFaultSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitFault
open TypedArrayBrands (Tokens Reader)
open StringPattern.Parser (safe restricted)
open Values (Text)

def standalone (ctor : String) (t : Tokens) : Option Form := do
  let ((sep,fs),u) ← object ctor t
  guard (distinct [ctor,sep])
  if let some ((lim,gs),v) := object ctor u then
    guard (distinct [ctor,sep,lim])
    let .text s::.dot::.word "split"::.lp::.word x::.comma::.word y::w ← assertion ctor v
      | none
    guard (x == sep && y == lim && close w)
    return .literal s fs (.argument gs)
  let .text s::.dot::.word "split"::.lp::.word x::.comma::.decimal n::w ← assertion ctor u
    | none
  guard (x == sep && n ≤ 9007199254740991 && close w)
  return .literal s fs (.numeric n)

def forward (f recv sep : String) : Tokens → Option Tokens
  | .word name::.dot::.word "call"::.lp::.word x::.comma::.word y::.comma::.word "Symbol"::
      .lp::.rp::t => if name == f && x == recv && y == sep then some t else none
  | _ => none

def preflight (f recv splitter : String) (t : Tokens) : Option (String × Tokens) := do
  let .word "try"::.lc::u := t | none
  let .rp::.semi::.rc::.word "catch"::.lp::.word e::.rp::.lc::.word "assert"::.dot::
    .word "sameValue"::.lp::.word ref::.comma::.word "undefined"::.comma::.text _::.rp::
    .semi::.rc::v ← forward f recv splitter u | none
  guard (ref = e)
  return (e,v)

def borrowed (ctor f : String) (t : Tokens) : Option Form := do
  let ((recv,rs),u) ← object ctor t
  let ((splitter,[(.splitter,.empty)]),v) ← object ctor u | none
  let (e,w) ← preflight f recv splitter v
  let ((sep,fs),tail) ← object ctor w
  guard (distinct [ctor,f,recv,splitter,e,sep])
  guard (close (← forward f recv sep (← assertion ctor tail)))
  return .borrowed rs fs

def parse (ts : Lex.Tokens) : Option Program := do
  guard (restricted ts)
  let (ctor,t) ← declaration (ts.map Lex.Token.kind)
  match t with
  | .word "var"::.word f::.gt::.word "String"::.dot::.word "prototype"::.dot::.word "split"::
      .semi::u => return ⟨ctor,← borrowed ctor f u⟩
  | _ => return ⟨ctor,← standalone ctor t⟩

end JsProof.Test262.StringSplitFault
