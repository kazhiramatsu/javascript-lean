import Test262IteratorSearchSyntax

/-!
The optional binding is resolved only after it is initialized.
A template accepts either an immutable scalar argument or the actual
helper call at the needle position. The second fromIndex must name
the receiver-specific object. Comments cannot bridge a split arrow.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open ArraySearch (Method Request Query Searches Visits Trail)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

namespace Read
abbrev Binding := Option (String × Nat)

def helper (x : Name) : Reader Nat := fun t => do
  let (n,t) ← nat (← take (use x) t)
  guard (n ≤ 10)
  return (n,← take [.rp] t)

def bind (x : Name) : Reader Binding := fun t => do
  if let some t := take [.word "let"] t then
    let (n,t) ← word t
    guard (n == "n" || n == "n0" || n == "n1" || n == "n2")
    let (v,t) ← helper x (← take [.eq] t)
    return (some (n,v),← take [.semi] t)
  return (none,t)

def needle (x : Name) (env : Binding) : Reader (Option Nat) := fun t => do
  if let some t := take [.word "undefined"] t then return (none,t)
  if let some (n,t) := helper x t then return (some n,t)
  let some (id,n) := env | none
  return (some n,← take [.word id] t)

def front : Reader (Method × Name × Option Bool) := fun t => do
  if let some t := IteratorResizeCallback.Read.same t then
    let ((s,x),t) ← IteratorLocate.Read.header t
    let m ← match s with
      | "indexOf" => some Method.indexOf
      | "lastIndexOf" => some Method.lastIndexOf
      | _ => none
    return ((m,x,none),t)
  let t ← take [.word "assert",.lp] t
  let neg := take [.bang] t
  let (("includes",x),t) ← IteratorLocate.Read.header (neg.getD t) | none
  return ((.includes,x,some neg.isNone),t)

def offset (last : Bool) : Reader (Option Number) := fun t => do
  if last then return (none,← take [.comma,.word "evil",.rp] t)
  if let some t := take [.rp] t then return (none,t)
  let (n,t) ← number (← take [.comma] t)
  return (some n,← take [.rp] t)

def finish (out : Option Bool) : Reader Datum := fun t => do
  if let some b := out then return (.flag b,← take [.rp,.semi] t)
  let (d,t) ← datum (← take [.comma] t)
  return (d,← take [.rp,.semi] t)

def check (x : Name) (env : Binding) (last : Bool) : Reader (Assertion × Option Number) :=
    fun t => do
  let ((m,y,out),t) ← front t
  guard (x = y)
  let (d,t) ← needle x env (← take [.comma] t)
  let (a,t) ← offset last t
  let (expected,t) ← finish out t
  return ((⟨m,d,expected⟩,a),t)

def scenario : Reader Case := fun t => do
  let (n,t) ← bytesFor "ctors" t
  let ((x,fixed),t) ← array n t
  let (w,t) ← write x t
  let (a,t) ← change t
  let (env,t) ← bind x t
  let ((first,fromIndex),t) ← check x env false t
  let ((last,_),t) ← check x env true t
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
end JsProof.Test262.IteratorSearch
