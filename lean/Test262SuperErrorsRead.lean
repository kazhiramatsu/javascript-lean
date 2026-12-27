import Test262SuperMethodScope
import ObjectSuperStore
import ObjectIntegrityOrdinary
import Test262ClassReturnConstruct
import Test262AssignmentVariableRealm

/-!
Read null prototypes, throwing key expressions, conversion failures,
missing names, early this access and frozen receivers. A strict class
method remains distinct from an ordinary object method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperErrors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Host Scope Name)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Fault where
  | nullBase (name : Name)
  | absent | direct | conversion
  deriving Repr, Lean.ToExpr

inductive Expected where
  | reference | type | identity
  deriving Repr, Lean.ToExpr

structure Freeze where
  first : Name
  before : Nat
  second : Name
  after : Nat
  caught : Option Expected
  deriving Repr, Lean.ToExpr

inductive Program where
  | access (host : Host) (fault : Fault) (expected : Expected)
  | unbound (name : Name) (expected : Expected)
  | frozen (host : Host) (trial : Freeze)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (assertionEnd)
open SuperMethod.Read (call target text)

def caught := take [.word "var",.word "caught",.semi]
def throwing := take [.word "var",.word "thrown",.eq,.word "new",.word "Test262Error",.lp,.rp,.semi]

def field (x : String) (t : Tokens) : Option (Name × Tokens) := do
  let t ← take [.word "super"] t
  if let some t := take [.dot,.word x] t then return (.dot x,t)
  let (s,t) ← text (← take [.lb] t)
  guard (decide (s = GeneratorMeta.ascii x))
  return (.computed s,← take [.rb] t)

def assertion (t : Tokens) : Option Expected := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word "caught",.comma,
    .str (GeneratorMeta.ascii "object")] t
  let (ctor,t) ← word (← take [.word "assert",.dot,.word "sameValue",.lp,.word "caught",
    .dot,.word "constructor",.comma] (← assertionEnd t))
  let [] ← assertionEnd t | none
  match ctor with
  | "ReferenceError" => return .reference
  | "TypeError" => return .type
  | _ => none

def start (host : Host) (nullBase : Bool) (t : Tokens) : Option Tokens := do
  let t ← match host with
    | .cls => take ([.word "class",.word "C"] ++
        (if nullBase then [.word "extends",.word "null"] else []) ++ [.lc]) t
    | .literal => take [.word "var",.word "obj",.eq,.lc] t
  take [.word "method",.lp,.rp,.lc] t

def finish (host : Host) (nullBase : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.rc,.rc] t
  let t ← match host with
    | .cls => some t
    | .literal => do
      let t ← take [.semi] t
      if nullBase then take [.word "Object",.dot,.word "setPrototypeOf",.lp,
        .word "obj",.comma,.word "null",.rp,.semi] t else some t
  call host t

def handler := take [.rc,.word "catch",.lp,.word "err",.rp,.lc,.word "caught",.eq,
  .word "err",.semi,.rc]
def attempt := take [.word "try",.lc]

def nullBase (host : Host) (t : Tokens) : Option Program := do
  let (n,t) ← field "x" (← attempt (← start host true (← caught t)))
  let t ← handler (← take [.semi] t)
  return .access host (.nullBase n) (← assertion (← finish host true t))

def missing (host : Host) (t : Tokens) : Option Program := do
  let t ← attempt (← start host false (← caught t))
  let t ← handler (← take [.word "super",.lb,.word "test262unresolvable",.rb,.semi] t)
  return .access host .absent (← assertion (← finish host false t))

def unbound (t : Tokens) : Option Program := do
  let t ← take [.word "class",.word "C",.word "extends",.word "Object",.lc,.word "constructor",
    .lp,.rp,.lc,.word "try",.lc] (← caught t)
  let (n,t) ← field "x" t
  let t ← take [.rc,.rc,.word "try",.lc,.word "new",.word "C",.lp,.rp,.semi,.rc,
    .word "catch",.lp,.word "_",.rp,.lc,.rc] (← handler (← take [.semi] t))
  return .unbound n (← assertion t)

def throws (host : Host) (convert : Bool) (t : Tokens) : Option Program := do
  let t ← throwing t
  let t ← if convert then
      take [.word "var",.word "badToString",.eq,.lc,.word "toString",.colon,.word "function"] t
    else take [.word "function",.word "thrower"] (← caught t)
  let t ← take [.lp,.rp,.lc,.word "throw"] t
  sameLine t
  let t ← take [.word "thrown",.semi,.rc] t
  let t ← if convert then caught (← take [.rc,.semi] t) else some t
  let t ← attempt (← start host false t)
  let key : List Lexeme := if convert then [.word "badToString"] else [.word "thrower",.lp,.rp]
  let t ← handler (← take ([.word "super",.lb] ++ key ++ [.rb,.semi]) t)
  let [] ← assertionEnd (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "caught",.comma,.word "thrown"] (← finish host false t)) | none
  return .access host (if convert then .conversion else .direct) .identity

def write (x : String) (t : Tokens) : Option (Name × Nat × Tokens) := do
  let (n,t) ← field x t
  let ⟨.number num,_⟩::t ← take [.eq] t | none
  return (n,num,← take [.semi] t)

def own (neg : Bool) (prop : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.lp] t
  let t ← if neg then take [.bang] t else some t
  assertionEnd (← take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
    .dot,.word "call",.lp,.word "obj",.comma,.str (GeneratorMeta.ascii prop),.rp] t)

def frozen (host : Host) (trapped : Bool) (t : Tokens) : Option Program := do
  let t ← if trapped then caught t else some t
  let (x,a,t) ← write "x" (← start host false t)
  let t ← take ([.word "Object",.dot,.word "freeze",.lp] ++ target host ++ [.rp,.semi]) t
  let t ← if trapped then attempt t else some t
  let (y,b,t) ← write "y" t
  if trapped then
    let expected ← assertion (← finish host false (← handler t))
    return .frozen host ⟨x,a,y,b,some expected⟩
  let .literal := host | none
  let [] ← own true "y" (← own false "x" (← finish host false t)) | none
  return .frozen host ⟨x,a,y,b,none⟩

def method (host : Host) (t : Tokens) :=
  nullBase host t <|> missing host t <|> throws host false t <|> throws host true t <|>
    frozen host true t <|> frozen host false t

end Read

def parse (t : Tokens) := Read.unbound t <|> Read.method .cls t <|> Read.method .literal t
end JsProof.Test262.SuperErrors
