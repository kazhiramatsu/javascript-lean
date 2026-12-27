import Test262MemberIdentifierLex

/-!
An ordinary object followed by a dot assignment and a separate bracket
observation, or an object with a computed key and an arrow returning
that object. Escaped reserved words are accepted solely as properties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MemberIdentifier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Property (Expression)


inductive Access where
  | dot (name : String)
  | computed
  deriving Repr, Lean.ToExpr

structure Query where
  property : Text
  expected : V
  deriving Repr, Lean.ToExpr

inductive Program where
  | plain (x name : String) (rhs : V) (check : Query)
  | complex (k : Text) (old : V) (called : Bool) (path : Access) (rhs : V)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)

def member (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word (← take [.dot] t)
  guard (Identifier.shape x && !Realm.names.contains x)
  return (x,t)

def plain (t : Tokens) : Option Program := do
  let (x,t) ← Compound.Read.binding t
  let (name,t) ← member (← take [.eq,.lc,.rc,.semi,.word x] t)
  let (v,t) ← literal (← take [.eq] t)
  let t ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,.word x,.lb] t
  let (.string label,t) ← stringKey t | none
  let (expected,t) ← literal (← take [.rb,.comma] t)
  let [] ← assertionEnd t | none
  return .plain x name v ⟨label,expected⟩

def complex (t : Tokens) : Option Program := do
  let (.string k,t) ← stringKey (← take [.word "let",.word "v",.eq] t) | none
  guard (k != GeneratorMeta.ascii "f")
  let (old,t) ← literal (← take [.semi,.word "let",.word "o",.eq,.lc,.lb,.word "v",.rb,.colon] t)
  let t ← take [.comma,.word "f",.lp,.rp,.lc,.rc,.rc,.semi,
    .word "let",.word "f",.eq,.lp,.rp] t
  sameLine t
  let t ← take [.arrow,.word "o",.semi] t
  let call := take [.word "f",.lp,.rp] t
  let t ← call <|> take [.word "o"] t
  let (path,t) ← if let some (name,t) := member t then pure (Access.dot name,t)
    else do pure (Access.computed,← take [.lb,.word "v",.rb] t)
  let (v,t) ← literal (← take [.eq] t)
  let [] ← endStatement t | none
  return .complex k old call.isSome path v
end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := ProtoRealm.Read.take [.word "var"] ts then return ← Read.plain t
  Read.complex ts

theorem member_valid {t rest : Tokens} {x : String}
    (ok : Read.member t = some (x,rest)) :
    Identifier.shape x = true ∧ Realm.names.contains x = false := by
  unfold Read.member at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,valid,done⟩ := unpack ok
  cases done
  have checked := guarded valid
  rw [Bool.and_eq_true] at checked
  refine ⟨checked.1,?_⟩
  cases h : Realm.names.contains x with
  | false => rfl
  | true => rw [h] at checked; cases checked.2
end JsProof.Test262.MemberIdentifier
