import Test262ClassDefault
import Test262RealmNames

/-!
Two-argument class forwarding with an explicit bound receiver. Keep
all observation names, including any observation of an earlier result.
Only side-effect-free primitive expressions can be bound or supplied.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ClassDefault (Machine argument Class Term)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

abbrev Tokens := ClassDefault.Tokens
def lexAll := ClassDefault.lexAll

inductive Cmd where
  | bind (name : String) (args : List V)
  | call (fn : String) (args : List V)
  | create (name fn : String) (args : List V)
  | field (owner prop : String) (expected : V)
  | proto (owner : String)
  deriving Repr, Lean.ToExpr

def Cmd.binding : Cmd → Bool
  | .bind .. => true
  | _ => false

def Cmd.creation : Cmd → Bool
  | .create .. => true
  | _ => false

def Cmd.observes : Cmd → Bool
  | .call .. | .field .. | .proto .. => true
  | _ => false

structure Program where
  parent : String
  child : String
  object : String
  cmds : List Cmd
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ClassDefault.Read (className same args call)

def name : Reader String := fun t => do
  let (x,t) ← word t
  guard (Realm.available x)
  return (x,t)

def finish (t : Tokens) : Option Tokens := do
  if let some t := take [.rp,.semi] t then return t
  let ⟨.str _,_⟩::t ← take [.comma] t | none
  take [.rp,.semi] t

def variableStmt (child obj : String) : Reader Cmd := fun t => do
  let (x,t) ← name (← take [.word "var"] t)
  let t ← take [.eq] t
  if let some t := take [.word "new"] t then
    let (fn,t) ← name t
    let (vs,t) ← call t
    return (.create x fn vs,← take [.semi] t)
  let t ← take [.word child,.dot,.word "bind",.lp,.word obj] t
  if let some t := take [.rp,.semi] t then return (.bind x [],t)
  let (vs,t) ← args 6 (← take [.comma] t)
  return (.bind x vs,← take [.semi] t)

def throws : Reader Cmd := fun t => do
  let (fn,t) ← name (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] t)
  let (vs,t) ← call t
  return (.call fn vs,← finish (← take [.semi,.rc] t))

def assertion (child : String) : Reader Cmd := fun t => do
  let t ← same t
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] t then
    let (x,t) ← name t
    return (.proto x,← finish (← take [.rp,.comma,.word child,.dot,.word "prototype"] t))
  let (x,t) ← name t
  let (prop,t) ← word (← take [.dot] t)
  guard (prop == "x" || prop == "y")
  let (v,t) ← ProxyOrigin.Read.literal (← take [.comma] t)
  return (.field x prop v,← finish t)

def commands (child obj : String) : Nat → Tokens → Option (List Cmd)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← variableStmt child obj t <|> throws t <|> assertion child t
    return c::(← commands child obj n t)

def signature :=
  take [.word "constructor",.lp,.word "x",.comma,.word "y",.rp,.lc]

def program (t : Tokens) : Option Program := do
  let (parent,t) ← className (← take [.word "class"] t)
  let t ← signature (← take [.lc] t)
  let t ← take [.word "this",.dot,.word "x",.eq,.word "x",.semi,.word "this",.dot,
    .word "y",.eq,.word "y",.semi,.rc,.rc,.word "var"] t
  let (obj,t) ← name t
  guard (obj != "x" && obj != "y")
  let (child,t) ← className (← take [.eq,.lc,.rc,.semi,.word "class"] t)
  guard (parent != child)
  let t ← signature (← take [.word "extends",.word parent,.lc] t)
  let t ← same (← take [.word "super",.lp,.word "x",.comma,.word "y",.rp,.semi] t)
  let t ← finish (← take [.word "this",.word "!==",.word obj,.comma,.word "true"] t)
  let cs ← commands child obj 64 (← take [.rc,.rc] t)
  guard (cs.any Cmd.binding && cs.any Cmd.creation && cs.any Cmd.observes)
  return ⟨parent,child,obj,cs⟩

end Read
def parse := Read.program
end JsProof.Test262.ClassBound
