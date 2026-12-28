import Test262TypedWindow

/-!
Read all declarations and complete assertions. The error constructor,
source of failure, argument order and method must agree.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)

open TypedWindow (Event Memory Setup symId firstId secondId ops initial emit raise)

abbrev Tokens := Lex.Tokens
def lexAll := TypedWindow.lexAll

inductive Cause where
  | symbol
  | valueOf
  | toString
  deriving Repr, Lean.ToExpr, DecidableEq

def Cause.setup : Cause → Setup
  | .symbol => .symbol
  | _ => .throwing

def Cause.source : Cause → V
  | .symbol => .symbol symId
  | .valueOf => .object firstId
  | .toString => .object secondId

def Cause.name : Cause → String
  | .symbol => "s"
  | .valueOf => "o1"
  | .toString => "o2"

def Cause.error : Cause → String
  | .symbol => "TypeError"
  | _ => "Test262Error"

structure Program where
  family : Family
  method : Method
  stop : Bool
  symbolic : Bool
  deriving Repr, Lean.ToExpr

def Program.input (p : Program) : Input := ⟨p.family,[]⟩
def Program.steps (p : Program) : List Cause :=
  if p.symbolic then [.symbol] else [.valueOf,.toString]

def request (method : Method) (stop : Bool) (c : Cause) : Request :=
  if stop then ⟨method,num 0,c.source⟩ else ⟨method,c.source,.undef⟩

namespace Read

def setup : Reader Bool := fun t => do
  if let some t := take (binding "s" ++ TypedSetGate.Read.symbol ++ [.semi]) t then
    return (true,t)
  let t ← take (TypedSetGate.Read.objects false "o1" "valueOf") t
  return (false,← take (TypedSetGate.Read.objects false "o2" "toString") t)

def assertion (c : Cause) : Reader (Method × Bool) := fun t => do
  let (m,t) ← TypedWindow.Read.method (← take (raises c.error ++ [.word "sample",.dot]) t)
  let t ← take [.lp] t
  let (stop,t) := match take [.decimal 0,.comma] t with
    | some u => (true,u)
    | none => (false,t)
  return ((m,stop),← take [.word c.name,.rp,.semi,.rc,.rp,.semi] t)

end Read

def parse (t : Tokens) : Option Program := do
  let (symbolic,t) ← Read.setup t
  let (family,t) ← TypedCallback.Read.family t
  let t ← take (binding "sample" ++ [.word "new",.word "TA",.lp,.word "makeCtorArg",
    .lp,.decimal 0,.rp,.rp,.semi]) t
  let ((method,stop),t) ← Read.assertion (if symbolic then .symbol else .valueOf) t
  let tail := if symbolic then some t else do
    let (call,t) ← Read.assertion .toString t
    guard (call = (method,stop))
    return t
  let [] ← TypedSpecies.Read.endAll (← tail) | none
  return ⟨family,method,stop,symbolic⟩
end JsProof.Test262.TypedWindowGate
