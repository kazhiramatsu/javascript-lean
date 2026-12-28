import ObjectArrayOfLaws
import Test262IteratorBuildObserve
import ObjectIntegrityProxy

/-!
Array.of uses the evaluated argument list directly. The receiver
and constructor bodies are separate from value and throw assertions.
The grammar excludes bindings that can shadow the intrinsics.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOf
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open IteratorBuild.Read (small expected equal instanceOf)
open IteratorCopy.Read (endAssertion endObject define)
open Assign (lengthKey indexKey)
open ArrayOf (Site Ops End)
open Assignment.Closing (Hooks)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCopy.lexAll

inductive Builder where
  | array | missing | cosine | boundCosine
  | user | count | replace (seed : Nat) | record | throwStart | throwIndex
  | fixed | sealed | throwLength
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Observation where
  | index (k : Nat) (v : Datum)
  | length (n : Datum)
  | instance
  | hits (n : Datum)
  | argument (v : Datum)
  | receiver
  deriving Repr, Lean.ToExpr

inductive Expected where
  | values (claims : List Observation)
  | throws (what : IteratorCopy.Error)
  | descriptor (expected : Nat)
  deriving Repr, Lean.ToExpr

structure Trial where
  builder : Builder
  args : List Datum
  check : Expected
  poison : Bool := false
  deriving Repr, Lean.ToExpr

structure Program where
  calls : List Trial
  deriving Repr, Lean.ToExpr

def Program.helper (p : Program) := p.calls.any fun t =>
  match t.check with
  | .descriptor .. => true
  | _ => false

namespace Read

def args : Nat → Reader (List Datum)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rp] t then return ([],t)
    let (x,t) ← datum t
    if let some t := take [.rp] t then return ([x],t)
    let (xs,t) ← args n (← take [.comma] t)
    return (x::xs,t)

def ofMethod : Parts := [.word "Array",.dot,.word "of"]

def call : Parts := ofMethod ++ [.dot,.word "call",.lp]

def direct (t : Tokens) : Option (List Datum × Tokens) := do
  args 9 (← take (ofMethod ++ [.lp]) t)

def tailArgs (t : Tokens) : Option (List Datum × Tokens) := do
  if let some t := take [.rp] t then return ([],t)
  args 9 (← take [.comma] t)

def applied (name : String) : Reader (List Datum) := fun t => do
  tailArgs (← take (call ++ [.word name]) t)

def binding (name : String) : Parts := [.word "var",.word name,.eq]

def start (name : String) : Parts := [.word "function",.word name,.lp,.rp,.lc]

def index (name : String) : Reader Observation := fun t => do
  let (n,t) ← small (← take (IteratorBuild.Read.same ++ [.word name,.lb]) t)
  let (v,t) ← datum (← take [.rb,.comma] t)
  return (.index n v,← endAssertion t)

def indices (name : String) : Nat → Reader (List Observation)
  | 0,_ => none
  | fuel+1,t => do
    let some (a,t) := index name t | return ([],t)
    let (as,t) ← indices name fuel t
    return (a::as,t)

def elements (name : String) : Reader (List Observation) := fun t => do
  let (length,t) ← expected [.word name,.dot,.word "length"] t
  let (xs,t) ← indices name 13 t
  return (.length length::xs,t)

def arrays (seen : List String) : Nat → Tokens → Option (List Trial)
  | 0,_ => none
  | _+1,[] => some []
  | fuel+1,t => do
    let (name,t) ← word (← take [.word "var"] t)
    guard (["a","a1","a2","a3","a4","a5","a6"].contains name && !seen.contains name)
    let (args,t) ← direct (← take [.eq] t)
    let (obs,t) ← elements name (← take [.semi] t)
    let rest ← arrays (name::seen) fuel t
    return ⟨.array,args,.values obs,false⟩::rest

def custom (t : Tokens) : Option Program := do
  let t ← take (start "Coop" ++ [.rc] ++ binding "coop") t
  let (args,t) ← applied "Coop" t
  let (obs,t) ← elements "coop" (← take [.semi] t)
  let t ← take [.word "assert",.lp,.word "coop",.word "instanceof",.word "Coop"] t
  let [] ← endAssertion t | none
  return ⟨[⟨.user,args,.values (obs ++ [.instance]),false⟩]⟩

def source : Reader (Builder × List Datum) := fun t => do
  if let some (xs,t) := direct t then return ((.array,xs),t)
  let t ← take call t
  if let some t := take [.word "undefined"] t then
    let (xs,t) ← tailArgs t
    return ((.missing,xs),t)
  let t ← take [.word "Math",.dot,.word "cos"] t
  let b := take [.dot,.word "bind",.lp,.word "Math",.rp] t
  let (xs,t) ← tailArgs (b.getD t)
  return ((if b.isSome then .boundCosine else .cosine,xs),t)

def returns (first : Bool) : Nat → Tokens → Option (List Trial)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let lhs := if first then binding "result" else [.word "result",.eq]
    let ((c,xs),t) ← source (← take lhs t)
    let t ← instanceOf "Array" (← take [.semi] t)
    return ⟨c,xs,.values [.instance],false⟩::(← returns false n t)

end Read
end JsProof.Test262.ArrayOf
