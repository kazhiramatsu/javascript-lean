import JSourceCallReaderLex

/-! The accepted vocabulary is strictly smaller than Flow. One anonymous
function with exactly one parameter x, a mandatory use-strict directive,
zero or more of the commands below and a final return of x. Every call
uses a parenthesized function expression and an explicit argument list.
The only leaf expression is this. There is no implicit semicolon. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

abbrev Surface := Tree (List Param.Command)
variable {s src left right : String} {ts rest : Tokens} {q r : Code} {p : Pipe.Package}
  {plan : Surface} {args : List Surface} {fuel : Nat} {cmds : List Param.Command}

def operation : Param.Command → Tokens
  | .write true => [.x,.eq,.yes,.semi]
  | .write false => [.x,.eq,.no,.semi]
  | .reset false => [.loop,.lp,.semi,.x,.semi,.x,.eq,.no,.rp,.lc,.rc]
  | .reset true => [.loop,.lp,.semi,.x,.semi,.x,.eq,.no,.rp,.lc,.jump,.semi,.rc]

def body : List Param.Command → Tokens
  | [] => [.ret,.x,.semi,.rc,.rp,.lp]
  | cmd :: cmds => operation cmd ++ body cmds

def head (cmds : List Param.Command) : Tokens :=
  [.lp,.function,.lp,.x,.rp,.lc,.strict,.semi] ++ body cmds

def sep : List Surface → Tokens
  | [] => []
  | _ :: _ => [.comma]

mutual
def emit : Surface → Tokens
  | .input => [.self]
  | .call cmds args => head cmds ++ emitArgs args
def emitArgs : List Surface → Tokens
  | [] => [.rp]
  | first :: args => emit first ++ (sep args ++ emitArgs args)
end

theorem emit_start (plan : Surface) (rest : Tokens) :
    (emit plan ++ rest).head? ≠ some .rp := by
  cases plan <;> simp [emit,head]

theorem emit_length (plan : Surface) : 0 < (emit plan).length := by
  cases plan <;> simp [emit,head]

theorem args_length (args : List Surface) : 0 < (emitArgs args).length := by
  induction args with
  | nil => simp [emitArgs]
  | cons _ _ ih => rw [emitArgs,List.length_append,List.length_append]; omega

/- Preserve the structure of every expression, including discarded operands. -/
mutual
def surface : Code → Surface
  | .input => .input
  | .call p args => .call p.cmds (surfaceArgs args)
def surfaceArgs : List Code → List Surface
  | [] => []
  | q :: more => surface q :: surfaceArgs more
end

/-- Each module is normalized independently. This spelling, including
the export wrapper, is the source metadata of the translated closure. -/
def publish : Param.Command → String
  | .write true => "x = true; "
  | .write false => "x = false; "
  | .reset true => "for (; x; x = false) { continue; } "
  | .reset false => "for (; x; x = false) { } "

def moduleText (cmds : List Param.Command) : String :=
  "export function run(x) { " ++ String.join (cmds.map publish) ++ "return x; }"

mutual
def modules : Surface → CallTree.Text
  | .input => .input
  | .call cmds args => .call (moduleText cmds) (arguments args)
def arguments : List Surface → List CallTree.Text
  | [] => []
  | q :: args => modules q :: arguments args
end

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.emit_start
#print axioms JsProof.JSCert.Source.CallReader.emit_length
#print axioms JsProof.JSCert.Source.CallReader.args_length
