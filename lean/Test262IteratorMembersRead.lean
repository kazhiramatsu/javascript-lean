import Test262IteratorMembersRealm

/-!
Read the expected metadata and the three descriptor flags from
the complete source. Repeated paths have to agree. For the Array length
test keep the explicit numeric trial separate from the asserted value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)

inductive Field where
  | length | name
  deriving Repr, Lean.ToExpr

def Field.nameOf : Field → String
  | .length => "length"
  | .name => "name"

def Field.field (f : Field) := key f.nameOf

inductive Site where
  | data (m : Member) (f : Field)
  | species (f : Field)
  | unscopables
  deriving Repr, Lean.ToExpr

inductive Program where
  | check (site : Site) (q : Probe)
  | getter
  | accessor
  | length (expected : Datum) (trial : Nat)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .getter => false
  | _ => true

namespace Read

def arrayProto := take [.word "Array",.dot,.word "prototype"]
def verify := take [.word "verifyProperty",.lp]
def speciesSymbol := take [.word "Symbol",.dot,.word "species"]

def ofText (s : Text) : Option Field :=
  if s = ascii "length" then some .length
  else if s = ascii "name" then some .name else none

def member (s : String) : Option Member :=
  members.find? (fun m => m.name == s)

def metadata (ts : Tokens) : Option Program := do
  let (x,t) ← word (← take [.dot] (← arrayProto (← checkStart ts)))
  let m ← member x
  let (y,t) ← word (← take [.dot] t)
  let f ← ofText (ascii y)
  let (v,t) ← datum (← take [.comma] t)
  let t ← arrayProto (← verify (← close t))
  let t ← take [.dot,.word x,.comma,.str (ascii y),.comma,.lc,.word "enumerable",.colon] t
  let (e,t) ← boolean t
  let (w,t) ← boolean (← take [.comma,.word "writable",.colon] t)
  let (c,t) ← boolean (← take [.comma,.word "configurable",.colon] t)
  let [] ← take [.rc,.rp,.semi] ((take [.comma] t).getD t) | none
  return .check (.data m f) (.descriptor (some v) w e c)

def unscopables (ts : Tokens) : Option Program := do
  let t ← arrayProto (← verify ts)
  let t ← take [.comma,.word "Symbol",.dot,.word "unscopables",.comma,.lc] t
  return .check .unscopables (← flags none t)

def descriptor (name : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word name,.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word "Array",.comma] t
  take [.rp] (← speciesSymbol t)

def getter (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "thisVal",.eq,.lc,.rc,.semi] ts
  let t ← take [.dot,.word "get",.semi] (← descriptor "accessor" t)
  let t ← take [.word "accessor",.dot,.word "call",.lp,.word "thisVal",.rp,.comma,
    .word "thisVal"] (← checkStart t)
  let [] ← close t | none
  return .getter

def species (ts : Tokens) : Option Program := do
  let (name,_) ← word (← take [.word "var"] ts)
  guard (name = "desc" ∨ name = "descriptor")
  let t ← take [.semi] (← descriptor name ts)
  if let some t := verify t then
    let (k,t) ← text (← take [.word name,.dot,.word "get",.comma] t)
    let (v,t) ← datum (← take [.comma,.lc,.word "value",.colon] t)
    return .check (.species (← ofText k)) (← flags (some v) (← take [.comma] t))
  let t ← take [.word name,.dot,.word "set",.comma,.word "undefined"] (← checkStart t)
  let t ← take [.word "typeof",.word name,.dot,.word "get",.comma,.str (ascii "function")]
    (← checkStart (← close t))
  let t ← take [.word "verifyNotWritable",.lp,.word "Array",.comma] (← close t)
  let t ← speciesSymbol (← take [.comma] (← speciesSymbol t))
  let t ← take [.rp,.semi,.word "verifyNotEnumerable",.lp,.word "Array",.comma] t
  let t ← take [.rp,.semi,.word "verifyConfigurable",.lp,.word "Array",.comma]
    (← speciesSymbol t)
  let [] ← take [.rp,.semi] (← speciesSymbol t) | none
  return .accessor

def lengthCheck (word : String) (t : Tokens) : Option Tokens := do
  let t ← arrayProto (← take [.word word,.lp] t)
  take [.comma,.str (ascii "length")] t

def length (ts : Tokens) : Option Program := do
  let t ← arrayProto (← checkStart ts)
  let (x,t) ← datum (← take [.dot,.word "length",.comma] t)
  let t ← take [.rp,.semi] (← lengthCheck "verifyNotEnumerable" (← close t))
  let ⟨.decimal n,_,_⟩::t ← take [.comma,.word "false",.comma] (← lengthCheck "verifyWritable" t)
    | none
  guard (n > 0 ∧ n ≤ 128)
  let [] ← take [.rp,.semi] (← lengthCheck "verifyNotConfigurable" (← take [.rp,.semi] t)) | none
  return .length x n

end Read

def parse (ts : Tokens) : Option Program :=
  Read.metadata ts <|> Read.unscopables ts <|> Read.species ts <|> Read.getter ts <|> Read.length ts
end JsProof.Test262.IteratorMembers
