import Test262ClassAsiSyntax

/-!
Complete program reader and local newline laws. In particular,
a semicolon cannot be inserted at a supported continuation even if
the token is separated by a line terminator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAsi
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled capture fill stage)
open ClassStatic (blank)
open CompoundAccess (constant)

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (literal)
open ClassDefault.Read (natural same)
open ClassSchedule.Read (wordOf text boolean endClass)
open ObjectBox.Read (assertionEnd)

def array (t : Tokens) : Option (Start × Tokens) := do
  let (x,t) ← natural (← take [.word "var",.word "x",.eq] t)
  let (y,t) ← natural (← take [.semi,.word "var",.word "y",.eq] t)
  let (z,t) ← natural (← take [.semi,.word "var",.word "z",.eq,.lb] t)
  return (.array x y z,← take [.rb,.semi] t)

def start (t : Tokens) : Option (Start × Tokens) := do
  if let some t := take [.word "var",.word "obj",.eq,.lc,.rc] t then
    return (.object,← endClass true t)
  if let some pair := array t then return pair
  return (.empty,t)

def target (t : Tokens) : Option (Target × Tokens) := do
  if let some t := take [.word "C",.dot,.word "prototype"] t then return (.proto,t)
  if let some t := take [.word "C"] t then return (.ctor,t)
  if let some t := take [.word "c"] t then return (.local,t)
  return (.object,← take [.word "obj"] t)

def prop (t : Tokens) : Option (Text × Tokens) := do
  if let some t := take [.dot] t then
    let (name,t) ← label t
    return (GeneratorMeta.ascii name,t)
  let (name,t) ← safe (← take [.lb] t)
  return (name,← take [.rb] t)

def query (t : Tokens) : Option (Query × Tokens) := do
  if let some t := same t then
    let (dest,t) ← target t
    let (name,t) ← prop t
    let (v,t) ← literal (← take [.comma] t)
    return (.same dest name v,← assertionEnd t)
  let t ← take [.word "assert",.lp] t
  let neg := take [.bang] t
  let t ← take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
      .dot,.word "call",.lp] (neg.getD t)
  let (dest,t) ← target t
  let (k,t) ← text (← take [.comma] t)
  return (.own dest k neg.isNone,← assertionEnd (← take [.rp] t))

def queries : Nat → Tokens → Option (List Query)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (q,t) ← query t
    return q::(← queries n t)

def program (t : Tokens) : Option Program := do
  let (before,t) ← start t
  let expr := take [.word "var",.word "C",.eq] t
  let t ← if let some t := expr then take [.word "class",.lc] t
    else take [.word "class",.word "C",.lc] t
  let (fields,t) ← items 10 t
  guard (!fields.isEmpty)
  let (_,t) ← wordOf ["let","var"] (← endClass expr.isSome t)
  let t ← take [.word "c",.eq,.word "new",.word "C",.lp,.rp,.semi] t
  let checks ← queries 12 t
  guard (!checks.isEmpty)
  return ⟨before,expr.isSome,fields,checks⟩

theorem no_bracket (line : Bool) (t : Tokens) : boundary (⟨.lb,line⟩::t) = none := rfl
theorem no_in (line : Bool) (t : Tokens) : boundary (⟨.word "in",line⟩::t) = none := by
  cases line <;> rfl

theorem index_continues (s : Text) (n : Nat) (a b c : Bool) (t : Tokens) :
    textTail s (⟨.lb,a⟩::⟨.number n,b⟩::⟨.rb,c⟩::t) = some (.indexed s n,t) := rfl

theorem in_continues (x : String) (a b : Bool) (t : Tokens) :
    slotTail x (⟨.word "in",a⟩::⟨.word "z",b⟩::t) = some (.member x,t) := rfl

theorem key_continues (k : Text) (v : V) (a : Bool) (t u w z : Tokens)
    (name : safe t = some (k,u)) (rest : take [.rb,.eq] u = some z)
    (rhs : literal z = some (v,w)) :
    objTail (⟨.lb,a⟩::t) = some (.write k v,w) := by
  unfold objTail
  have first : take [.lb] (⟨.lb,a⟩::t) = some t := rfl
  rw [first]
  dsimp only
  exact repack name (repack rest (repack rhs rfl))

theorem accessor_boundary (line : Bool) (t : Tokens) :
    boundary (⟨.word "$",line⟩::t) = if line then some (⟨.word "$",line⟩::t) else none := by
  cases line <;> rfl
end Read

def parse := Read.program
end JsProof.Test262.ClassAsi
