import Test262AssignmentVariable
import Test262IntrinsicOwnMaterialize

/-!
A sloppy Script with a single write or a named function followed by
a descriptor query. The latter must refer to the same fresh name and
checks all four data-descriptor fields.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentGlobal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global initial scope ctx binding)
open Objects.Compound.Env (Record Resolves resolve_iff)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

structure Fields where
  value : V
  writable : V
  enumerable : V
  configurable : V
  deriving Repr, Lean.ToExpr

structure Program where
  name : String
  value : V
  observe : Option Fields
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ProxyOrigin.Read (stringKey)
open ObjectBox.Read (literal assertionEnd)

def field (member : String) (t : Tokens) : Option (V × Tokens) := do
  let (v,t) ← literal (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "desc",.dot,.word member,.comma] t)
  return (v,← assertionEnd t)

def functionBody (t : Tokens) : Option Program := do
  let (name,t) ← Compound.Read.binding t
  guard (name != "foo" && name != "desc")
  let (v,t) ← literal (← take [.eq] t)
  let (.string observed,t) ← stringKey (← take [.semi,.rc,.word "foo",.lp,.rp,.semi,
    .word "var",.word "desc",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word "this",.comma] t) | none
  guard (decide (observed = GeneratorMeta.ascii name))
  let (value,t) ← field "value" (← take [.rp,.semi] t)
  let (writable,t) ← field "writable" t
  let (enumerable,t) ← field "enumerable" t
  let (configurable,[]) ← field "configurable" t | none
  return ⟨name,v,some ⟨value,writable,enumerable,configurable⟩⟩
end Read

def parse (t : Tokens) : Option Program := do
  if let some t := ProtoRealm.Read.take [.word "function",.word "foo",.lp,.rp,.lc] t then
    return ← Read.functionBody t
  let (name,t) ← ProtoRealm.Read.word t
  guard (Realm.scriptIdentifier name || ["eval","arguments","yield"].contains name)
  let (v,t) ← ObjectBox.Read.literal (← ProtoRealm.Read.take [.eq] t)
  let [] ← ProtoRealm.Read.take [.semi] t | none
  return ⟨name,v,none⟩

def Program.prepare (p : Program) : Option World := do
  if p.observe.isNone then return initial
  let h ← AssignmentVariable.declare initial "desc"
  let (fn,t) := ObjectBox.generated h .undef
  let o ← t.node global
  let u := t.setNode global (o.put (key "foo") (.data fn true true false))
  guard (decide (ObjectBox.read u global (key "foo") = some fn))
  return u

def Program.slot (p : Program) :=
  if p.name == "eval" then Descriptor.data p.value true false true else .fresh p.value

def Program.action (p : Program) := binding false p.name (constant p.value)
end JsProof.Test262.AssignmentGlobal
