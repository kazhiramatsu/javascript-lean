import Test262KeyedIteratorRealm
import Test262IntrinsicOwnMaterialize
import Test262PrimitiveConstructGate

/-!
Separate property-helper scripts, isConstructor scripts and direct
assertions. Programs retain the observed values, flags, target brands
and the two independent constructor argument lists.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Initial)
open GeneratorMeta (Probe)

abbrev Tokens := KeyedTable.Tokens
def lexAll := KeyedTable.lexAll

inductive Helper where
  | bare | property | construct
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Slot where
  | species | size
  deriving Repr, Lean.ToExpr, DecidableEq

structure Site where
  brand : Brand
  slot : Slot
  deriving Repr, Lean.ToExpr, DecidableEq

def Site.key (s : Site) := match s.slot with
  | .species => Key.symbol Symbols.Constant.species.id
  | .size => GeneratorMeta.key "size"

def Site.owner (s : Site) := match s.slot with
  | .species => KeyedTable.ctor s.brand
  | .size => KeyedTable.proto s.brand

inductive Attribute where
  | rawSet | typeSet | typeGet
  deriving Repr, Lean.ToExpr, DecidableEq

structure Claim where
  part : Attribute
  expected : Datum
  deriving Repr, Lean.ToExpr

inductive Program where
  | metadata (s : Site) (property : Text) (q : Probe)
  | descriptor (s : Site) (first second : Claim) (write : Bool)
  | returnThis (s : Site)
  | name (s : Site) (expected : Datum)
  | aliasOf (b : Brand) (method : String) (q : Probe)
  | constructor (b : Brand) (expected : Bool) (arg : Initial)
  | standard (b : Brand) (expected : Bool) (arg : Initial)
  | direct (b : Brand) (first second : Initial)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Helper
  | .metadata .. | .descriptor .. | .aliasOf .. => .property
  | .constructor .. | .standard .. => .construct
  | _ => .bare

namespace Read
open KeyedTable.Read (Reader take text word kind datum label initial)

def strong : Reader Brand := fun t => do
  let (b,t) ← kind t
  guard (!b.weak)
  return (b,t)

def site : Reader Site := fun t => do
  let (b,t) ← strong t
  if let some t := take [.dot,.word "prototype",.comma] t then
    let (p,t) ← text t
    guard (decide (p = GeneratorMeta.ascii "size"))
    return (⟨b,.size⟩,t)
  return (⟨b,.species⟩,← take [.comma,.word "Symbol",.dot,.word "species"] t)

def own : Reader Site := fun t => do
  let (s,t) ← site (← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] t)
  return (s,← take [.rp] t)

def same (t : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] t

def expected : Reader Datum := fun t => do
  let (d,t) ← datum (← take [.comma] t)
  return (d,← take [.semi] (← label t))

def claim (x : String) : Reader Claim := fun t => do
  let t ← same t
  let type := take [.word "typeof"] t
  let (y,t) ← word (← take [.word x,.dot] (type.getD t))
  let part ← match type.isSome,y with
    | false,"set" => some Attribute.rawSet
    | true,"set" => some Attribute.typeSet
    | true,"get" => some Attribute.typeGet
    | _,_ => none
  let (d,t) ← expected t
  return (⟨part,d⟩,t)

def visibility (s : Site) (helper : String) (t : Tokens) : Option Tokens := do
  let (a,t) ← site (← take [.word helper,.lp] t)
  guard (decide (s = a))
  take [.rp,.semi] t

def access (s : Site) (x : String) (t : Tokens) : Option Program := do
  let (a,t) ← claim x t
  let (b,t) ← claim x t
  let write := take [.word "verifyNotWritable",.lp] t
  let t ← match write with
  | none => some t
  | some u => do
    let (d,u) ← site u
    guard (decide (d = s ∧ s.slot = .species))
    take [.comma,.word "Symbol",.dot,.word "species",.rp,.semi] u
  let t ← visibility s "verifyNotEnumerable" t
  let [] ← visibility s "verifyConfigurable" t | none
  return .descriptor s a b write.isSome

def boolean : Reader Bool := fun t => do
  let (.flag b,t) ← datum t | none
  return (b,t)

def probe (t : Tokens) : Option Probe := do
  let t ← take [.comma,.lc] t
  let (value,t) ← match take [.word "value",.colon] t with
    | none => some (none,t)
    | some u => do
      let (d,u) ← datum u
      pure (some d,← take [.comma] u)
  let (w,t) ← boolean (← take [.word "writable",.colon] t)
  let (e,t) ← boolean (← take [.comma,.word "enumerable",.colon] t)
  let (c,t) ← boolean (← take [.comma,.word "configurable",.colon] t)
  let [] ← take [.rc,.rp,.semi] ((take [.comma] t).getD t) | none
  return .descriptor value w e c

def descriptor (t : Tokens) : Option Program := do
  let (x,t) ← word (← take [.word "var"] t)
  guard (x == "desc" || x == "descriptor")
  let (s,t) ← own (← take [.eq] t)
  let t ← take [.semi] t
  if let some t := take [.word "verifyProperty",.lp,.word x,.dot,.word "get",.comma] t then
    let (k,t) ← text t
    guard (decide (k = GeneratorMeta.ascii "length" ∨ k = GeneratorMeta.ascii "name"))
    return .metadata s k (← probe t)
  if let some t := take [.word x,.dot,.word "get",.dot,.word "name"] (← same t) then
    let (d,[]) ← expected t | none
    return .name s d
  access s x t

def callThis (t : Tokens) : Option Program := do
  let (s,t) ← own (← take [.word "var",.word "thisVal",.eq,.lc,.rc,.semi,
    .word "var",.word "accessor",.eq] t)
  let t ← same (← take [.dot,.word "get",.semi] t)
  let [] ← take [.word "accessor",.dot,.word "call",.lp,.word "thisVal",.rp,
    .comma,.word "thisVal",.rp,.semi] t | none
  return .returnThis s

end Read
end JsProof.Test262.KeyedShape
