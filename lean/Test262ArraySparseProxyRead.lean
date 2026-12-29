import Test262ArraySparseProxyLex

/-!
The six closures retain their exact method, parameter list, template
prefix and Reflect arguments. The handler's closing parenthesis can
omit the semicolon only at the newline before assert.throws.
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
open ArraySparseExit (Start Probe)

inductive Trap where
  | report | define | presence | read | write | remove
  deriving Repr, Lean.ToExpr, DecidableEq

def Trap.name : Trap → String
  | .report => "getOwnPropertyDescriptor"
  | .define => "defineProperty"
  | .presence => "has"
  | .read => "get"
  | .write => "set"
  | .remove => "deleteProperty"

def Trap.label : Trap → String
  | .report => "GetOwnPropertyDescriptor:"
  | .define => "DefineProperty:"
  | .presence => "Has:"
  | .read => "Get:"
  | .write => "Set:"
  | .remove => "Delete:"

inductive Piece where
  | start (s : Start)
  | openProxy | trap (t : Trap) | closeProxy | invoke
  | compare | log (s : Text) | done | assertion (p : Probe)
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Start
  messages : List Text
  assertions : List Probe
  deriving Repr, Lean.ToExpr

namespace Read
local infixr:65 " +++ " => List.append

def initial (t : Tokens) : Option Piece := do
  let (s,t) ← ArraySparseExit.Read.start t
  guard (decide (s.method = .flip))
  let [] ← take (binding "traps" +++ [.lb,.rb,.semi]) t | none
  return .start s

def opening (name target : String) : Parts :=
  binding name +++ [.word "new",.word "Proxy",.lp,.word target,.comma,.word "allowProxyTraps",.lp,.lc]

def findTrap : String → Option Trap
  | "getOwnPropertyDescriptor" => some .report
  | "defineProperty" => some .define
  | "has" => some .presence
  | "get" => some .read
  | "set" => some .write
  | "deleteProperty" => some .remove
  | _ => none

def args (x : Trap) : Parts :=
  let rest : Parts := match x with
    | .define => [.comma,.word "desc"]
    | .read => [.comma,.word "r"]
    | .write => [.comma,.word "v",.comma,.word "r"]
    | _ => []
  [.lp,.word "t",.comma,.word "pk"] +++ rest +++ [.rp]

def trap (t : Tokens) : Option Piece := do
  let (name,t) ← word t
  let x ← findTrap name
  let t ← take (args x +++ [.lc] +++ push x.label) t
  let [] ← take ([.word "Reflect",.dot,.word x.name] +++ args x +++ [.semi,.rc,.comma])
    (← returned t) | none
  return .trap x

def piece (t : Tokens) : Option Piece := do
  if let some [] := take (opening "proxy" "arrayLike") t then return .openProxy
  if let some [] := take [.rc,.rp,.rp] t then return .closeProxy
  if let some [] := take [.rc,.rp,.rp,.semi] t then return .closeProxy
  if let some [] := ArraySparseExit.Read.call "proxy" .flip t then return .invoke
  if let some [] := take list t then return .compare
  if let some (s,[]) := logs t then return .log s
  if let some () := endLog t then return .done
  if let some (a,[]) := ArraySparseExit.Read.assertion t then return .assertion a
  initial t <|> trap t

end Read

def readPiece (s : String) : Option Piece :=
  if lastLine s then some .done else (lexAll s).bind Read.piece

def checks : List Piece → Option (List Probe)
  | [] => some []
  | .assertion x::rest => do return x::(← checks rest)
  | _ => none

def complete (s : Start) (acc : List Text) : List Piece → Option Program
  | .done::remaining => do return ⟨s,acc.reverse,← checks remaining⟩
  | .log x::rest => complete s (x::acc) rest
  | _ => none

def grouped : List Piece → Option Program
  | .start s::.openProxy::.trap .report::.trap .define::.trap .presence::.trap .read::
      .trap .write::.trap .remove::.closeProxy::.invoke::.compare::rest => complete s [] rest
  | _ => none
end JsProof.Test262.ArraySparseProxy
