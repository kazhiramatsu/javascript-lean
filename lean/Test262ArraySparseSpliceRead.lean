import Test262ArraySparseProxyRead

/-!
Closed productions for an ordinary sparse source, a custom species
returning a second Proxy and two independently checked handlers.
The has trap really calls Reflect.get with the missing third parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseSplice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySparseProxy (Tokens Trap lexAll lastLine)
open ArraySparseProxy.Read (returned opening args push)

inductive Piece where
  | setup (first last : Text)
  | firstProxy | length (s : Size) | presence | close
  | secondProxy | define
  | invoke (s : Size) | expected (s : Size)
  | compare | log (s : Text) | done
  deriving Repr, Lean.ToExpr

structure Program where
  first : Text
  last : Text
  size : Size
  count : Size
  want : Size
  messages : List Text
  deriving Repr, Lean.ToExpr

namespace Read
local infixr:65 " +++ " => List.append

def triple : Tokens → Option Tokens
  | ⟨.equal true false,_,_⟩::t => some t
  | _ => none

def setup (t : Tokens) : Option Piece := do
  let t ← take ([.word "function",.word "StopSplice",.lp,.rp,.lc,.rc] +++ binding "traps" +++
    [.lb,.rb,.semi,.word "var",.word "targetLength",.semi] +++ binding "array" +++ [.lb]) t
  let (first,t) ← text t
  let (last,t) ← text (← take [.comma,.comma] t)
  let t ← take [.rb,.semi,.word "array",.dot,.word "constructor",.eq,.lc,.lb,.word "Symbol",
    .dot,.word "species",.rb,.colon,.word "function",.lp,.word "n",.rp,.lc,
    .word "targetLength",.eq,.word "n",.semi] t
  let [] ← take [.word "target",.semi,.rc,.rc,.semi] (← returned t) | none
  return .setup first last

def reflect (op : Trap) : Parts :=
  [.word "Reflect",.dot,.word op.name] +++ args op +++ [.semi]

def head (name : String) (op : Trap) (label : String) : Parts :=
  [.word name] +++ args op +++ [.lc] +++ push label

def length (t : Tokens) : Option Piece := do
  let t ← take (head "get" .read "source.[[Get]]:" +++ [.word "if",.lp,.word "pk"]) t
  let t ← take [.str (ascii "length"),.rp] (← triple t)
  let (len,t) ← ArraySparseExit.Read.power (← returned t)
  let t ← returned (← take [.semi] t)
  let [] ← take (reflect .read +++ [.rc,.comma]) t | none
  return .length len

def presence (t : Tokens) : Option Piece := do
  let t ← returned (← take (head "has" .read "source.[[Has]]:") t)
  let [] ← take (reflect .read +++ [.rc,.comma]) t | none
  return .presence

def define (t : Tokens) : Option Piece := do
  let t ← take (head "defineProperty" .define "target.[[DefineProperty]]:" +++
    [.word "if",.lp,.word "pk"]) t
  let t ← take [.str (ascii "0"),.word "||",.word "pk"] (← triple t)
  let t ← returned (← take [.str (ascii "1"),.rp] (← triple t))
  let t ← ArraySparseExit.Read.thrown (← take (reflect .define) t)
  let [] ← take [.word "StopSplice",.lp,.rp,.semi,.rc,.rc,.rp,.rp,.semi] t | none
  return .define

def cut (t : Tokens) : Option Piece := do
  let t ← take (raises "StopSplice" +++ [.word "Array",.dot,.word "prototype",.dot,
    .word "splice",.dot,.word "call",.lp,.word "source",.comma,.decimal 0,.comma]) t
  let (count,t) ← ArraySparseExit.Read.power t
  let [] ← finish (← take [.rp,.semi,.rc] t) | none
  return .invoke count

def expect (t : Tokens) : Option Piece := do
  let t ← take (same +++ [.word "targetLength",.comma]) t
  let (s,t) ← ArraySparseExit.Read.power t
  let [] ← finish t | none
  return .expected s

def piece (t : Tokens) : Option Piece := do
  if let some [] := take (opening "source" "array") t then return .firstProxy
  if let some [] := take [.rc,.rp,.rp,.semi] t then return .close
  let p := binding "target" +++ [.word "new",.word "Proxy",.lp,.lb,.rb,.comma,
    .word "allowProxyTraps",.lp,.lc]
  if let some [] := take p t then return .secondProxy
  if let some [] := take ArraySparseProxy.Read.list t then return .compare
  if let some (s,[]) := ArraySparseProxy.Read.logs t then return .log s
  if let some () := ArraySparseProxy.Read.endLog t then return .done
  setup t <|> length t <|> presence t <|> define t <|> cut t <|> expect t

end Read

def readPiece (s : String) : Option Piece :=
  if lastLine s then some .done else (lexAll s).bind Read.piece

def messages : List Piece → Option (List Text)
  | [.done] => some []
  | .log s::rest => do return s::(← messages rest)
  | _ => none

def grouped : List Piece → Option Program
  | .setup a b::.firstProxy::.length n::.presence::.close::.secondProxy::.define::
      .invoke count::.expected want::.compare::rest => do
    return ⟨a,b,n,count,want,← messages rest⟩
  | _ => none
end JsProof.Test262.ArraySparseSplice
