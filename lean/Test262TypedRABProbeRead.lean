import Test262IteratorSearch
import Test262TypedRABLocate

/-!
Parser for the direct typed-array calls in the resize loops. Share the
loop, valueOf and local binding grammars with the borrowed Array methods.
The method must be read directly on the declared view and receives the
original arguments. A borrowed call has a different source grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABProbe
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open Resizable (Block)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted concrete)
open IteratorSearch (Case Edit Assertion entry start update argument)
open ArraySearch (Method Trail)
open KeyedTable.Read (take word datum Reader number)
open IteratorResize.Read (nat name)
open TypedArrays.Search (Input Backing Invoked Matched)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorSearch.lexAll

namespace Read
open IteratorSearch.Read (Binding bytesFor array write change bind needle offset finish)

def head (x : Name) : Reader (Method × Option Bool) := fun t => do
  if let some t := IteratorResizeCallback.Read.same t then
    let (method,t) ← word (← take [.word x.text,.dot] t)
    let m ← match method with
      | "indexOf" => some Method.indexOf
      | "lastIndexOf" => some Method.lastIndexOf
      | _ => none
    return ((m,none),← take [.lp] t)
  let t ← take [.word "assert",.lp] t
  let neg := take [.bang] t
  return ((.includes,some neg.isNone),← take [.word x.text,.dot,.word "includes",.lp] (neg.getD t))

def call (x : Name) (env : Binding) (last : Bool) : Reader (Assertion × Option Number) :=
    fun t => do
  let ((m,out),t) ← head x t
  let (d,t) ← needle x env t
  let (a,t) ← offset last t
  let (expected,t) ← finish out t
  return ((⟨m,d,expected⟩,a),t)

def scenario : Reader Case := fun t => do
  let (n,t) ← bytesFor "ctors" t
  let ((x,fixed),t) ← array n t
  let (w,t) ← write x t
  let (a,t) ← change t
  let (env,t) ← bind x t
  let ((first,fromIndex),t) ← call x env false t
  let ((last,_),t) ← call x env true t
  return (⟨n,fixed,w,a,first,fromIndex,last⟩,← take [.rc] t)

def scripts : Nat → Tokens → Option (List Case)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← scenario t
    return c :: (← scripts n t)
end Read

def parse (t : Tokens) := Read.scripts 8 t

def read (s : String) : Option Case := do
  let .ok t := lexAll s | none
  let (c,[]) ← Read.scenario t | none
  return c
end JsProof.Test262.TypedRABProbe
