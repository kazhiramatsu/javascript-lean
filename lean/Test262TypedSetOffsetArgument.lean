import Test262TypedSetStoreReceiver
import Test262TypedCallbackSyntax

/-!
A closed grammar of number-hint conversions. The ordinary method
slots, empty arrays and one-element arrays are distinct inputs. Arrays
are restricted to [] or [0] or [1], with no observable join hooks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Arg where
  | scalar (d : Datum)
  | plain (number tag : Option Datum)
  | array (x : Option Bool)
  deriving Repr, Lean.ToExpr

def returns : Reader Datum := fun t => do
  let t ← take [.colon,.word "function",.lp,.rp,.lc,.word "return"] t
  let (d,t) ← datum t
  return (d,← take [.semi,.rc] t)

def argument : Reader Arg := fun t => do
  if let some t := take [.lb,.rb] t then return (.array none,t)
  if let some t := take [.lb,.decimal 0,.rb] t then return (.array (some false),t)
  if let some t := take [.lb,.decimal 1,.rb] t then return (.array (some true),t)
  if let some t := take [.lc] t then
    if let some t := take [.rc] t then return (.plain none none,t)
    if let some t := take [.word "toString"] t then
      let (d,t) ← returns t
      if let some t := take [.rc] t then return (.plain none (some d),t)
      let (n,t) ← returns (← take [.comma,.word "valueOf"] t)
      return (.plain (some n) (some d),← take [.rc] t)
    let (d,t) ← returns (← take [.word "valueOf"] t)
    if let some t := take [.rc] t then return (.plain (some d) none,t)
    let (s,t) ← returns (← take [.comma,.word "toString"] t)
    return (.plain (some d) (some s),← take [.rc] t)
  let (d,t) ← datum t
  return (.scalar d,t)

/-- Method ids for the closed conversion heap. Slots 0 and 1 are the
source array-like and the offset argument. -/
def Arg.value : Arg → V
  | .scalar d => .primitive d
  | _ => .object 1

def objectPrototype : Object :=
  (({} : Object).put Conversion.valueOfKey (.data (.object 3) true false true)).put
    Conversion.toStringKey (.data (.object 4) true false true)

def arrayPrototype : Object :=
  ({prototype:=some 2} : Object).put Conversion.toStringKey (.data (.object 8) true false true)

def own (o : Object) (k : Key) (id : Nat) : Option Datum → Object
  | none => o
  | some _ => o.put k (.fresh (.object id))

def Arg.object : Arg → Object
  | .scalar _ => {}
  | .plain n s =>
    own (own {prototype:=some 2} Conversion.valueOfKey 5 n) Conversion.toStringKey 6 s
  | .array none => Arrays.build (some 7) 0 []
  | .array (some b) => Arrays.build (some 7) 1 [some (num (if b then 1 else 0))]

def Arg.calls : Arg → List Nat
  | .scalar _ => []
  | .plain (some _) _ => [5]
  | .plain none (some _) => [6,3]
  | .plain none none => [4,3]
  | .array _ => [8,3]
end JsProof.Test262.TypedSetOffset
