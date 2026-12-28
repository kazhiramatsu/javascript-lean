import Test262TypedCallbackImage
import Test262TypedCallbackRead

/-!
Read the non-callable test matrix. The only regular expression
is the complete literal /./ after an opening parenthesis. No flags or
trailing source are absorbed. A real function is a negative control.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedArrayStates (Layout)
open TypedCallback (lookup Inherited)
open TypedCallback.Read (method family named finish raises simple)


abbrev Tokens := Lex.Tokens

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, '/'::'.'::'/'::cs => do
    let ⟨.lp,_,_⟩::_ := rev | none
    scan (pos+3) false (⟨.word "/./",pos,line⟩::rev) n cs
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← KeyedScan.atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported typed callback token"
  else reject "syntax" "unsupported Unicode line separator"

inductive Candidate where
  | missing
  | scalar (value : Datum)
  | symbol (description : Text)
  | sample | plain | array | regexp | function
  deriving Repr, Lean.ToExpr

structure Expectation where
  method : Method
  callback : Candidate
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  source : Column
  assertions : List Expectation
  deriving Repr, Lean.ToExpr

def Program.sample (p : Program) : Sample := ⟨p.family,true,false,false,p.source⟩

def parameter : Reader Candidate := fun t => do
  if let some t := take [.rp] t then return (.missing,t)
  if let some t := take [.word "sample",.rp] t then return (.sample,t)
  if let some t := take [.lc,.rc,.rp] t then return (.plain,t)
  if let some t := take [.lb,.rb,.rp] t then return (.array,t)
  if let some t := take [.word "/./",.rp] t then return (.regexp,t)
  if let some t := take (simple ++ [.rc,.rp]) t then return (.function,t)
  if let some t := take [.word "Symbol",.lp] t then
    let (s,t) ← text t
    return (.symbol s,← take [.rp,.rp] t)
  let (d,t) ← datum t
  return (.scalar d,← take [.rp] t)

def assertion : Reader Expectation := fun t => do
  let (op,t) ← method (← take (raises "TypeError" ++ [.word "sample"]) t)
  let (arg,t) ← parameter t
  return (⟨op,arg⟩,← finish (← take [.semi,.rc] t))

def history : Nat → Tokens → Option (List Expectation)
  | 0,_ => none
  | n+1,t => do
    if let some [] := take [.rc,.rp,.semi] t then return []
    let (a,t) ← assertion t
    return a :: (← history n t)

def parse (t : Tokens) : Option Program := do
  let (f,t) ← family t
  let (xs,t) ← named f "sample" t
  return ⟨f,xs,← history 24 t⟩
end JsProof.Test262.TypedCallbackGate
