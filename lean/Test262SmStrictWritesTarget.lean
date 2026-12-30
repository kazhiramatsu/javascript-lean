import Test262SmStrictWritesRead

/-!
Preserve raw numeric indices until ToPropertyKey, postfix line terminator restrictions and separate reads after assignments. Only known own properties are admitted. No string prototype fallback is approximated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictWrites
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open Objects.Update (Operation)

inductive Base where
  | object (factory : Factory)
  | primitive (s : Text)
  deriving Repr

inductive Slot where
  | all | write | config | both | length | index (i : Nat)
  deriving Repr,DecidableEq

def Slot.raw : Slot → V
  | .all => str "all"
  | .write => str "nowrite"
  | .config => str "noconfig"
  | .both => str "noble"
  | .length => str "length"
  | .index i => num i

def owns : Base → Slot → Bool
  | .object (.ordinary _),.all | .object (.ordinary _),.write
  | .object (.ordinary _),.config | .object (.ordinary _),.both => true
  | .object (.array _),.index i => i < 4
  | .primitive _,.length | .object (.string _),.length => true
  | .primitive s,.index i | .object (.string s),.index i => i < s.length
  | _,_ => false

def slot : Tokens → Option (Slot × Tokens)
  | ⟨.dot,_⟩::⟨.word "all",_⟩::t => some (.all,t)
  | ⟨.dot,_⟩::⟨.word "nowrite",_⟩::t => some (.write,t)
  | ⟨.dot,_⟩::⟨.word "noconfig",_⟩::t => some (.config,t)
  | ⟨.dot,_⟩::⟨.word "noble",_⟩::t => some (.both,t)
  | ⟨.dot,_⟩::⟨.word "length",_⟩::t => some (.length,t)
  | ⟨.lb,_⟩::⟨.number i,_⟩::⟨.rb,_⟩::t => some (.index i,t)
  | _ => none

inductive Kind where
  | assignment (rhs : Nat) (readBack : Bool)
  | delete
  | update (op : Operation)
  deriving Repr

structure Query where
  strict : Bool
  base : Base
  access : Slot
  kind : Kind
  deriving Repr

def finishCode (t : Tokens) : Option Unit := do
  let [] ← finish t | none
  pure ()

def call (e : Env) : Tokens → Option (Factory × Tokens)
  | ⟨.word name,_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => do pure (← lookup name e,t)
  | _ => none

def action (b : Base) (id : String) (t : Tokens) : Option (Slot × Kind) := do
  let delete := (take [.word "delete"] t).isSome
  let t := (take [.word "delete"] t).getD t
  let t ← take [.word id] t
  let (k,t) ← slot t
  guard (owns b k)
  if delete then
    finishCode t
    return (k,.delete)
  let (n,t) ← numberToken (← take [.eq] t)
  let (r,t) ← slot (← take [.semi,.word id] t)
  guard (decide (r = k))
  finishCode t
  pure (k,.assignment n true)

def localCode (e : Env) : Tokens → Option (Base × Slot × Kind)
  | ⟨.word "var",_⟩::⟨.word x,_⟩::⟨.eq,_⟩::t => do
    let (f,t) ← call e t
    guard (f.localName == x)
    let b := Base.object f
    pure (b,← action b x (← take [.semi] t))
  | _ => none

def primitive (t : Tokens) : Option (Base × Slot × Kind) := do
  let del := take [.word "delete"] t
  let (s,t) ← textToken (del.getD t)
  let b := Base.primitive s
  let (k,t) ← slot t
  guard (owns b k)
  if del.isSome then
    finishCode t
    return (b,k,.delete)
  let (n,t) ← numberToken (← take [.eq] t)
  finishCode t
  pure (b,k,.assignment n false)

def update (e : Env) (t : Tokens) : Option (Base × Slot × Kind) := do
  let pre := SmStrictSyntax.update t
  let (f,t) ← call e ((pre.map Prod.snd).getD t)
  let (k,t) ← slot t
  let b := Base.object f
  guard (owns b k)
  let (up,t) ← match pre with
    | some (inc,_) => some (inc,t)
    | none => do SmStrictSyntax.update (← tight t)
  finishCode t
  pure (b,k,.update ⟨if up then .inc else .dec, if pre.isSome then .before else .after⟩)

def shape (e : Env) : SmStrictSyntax.Shape Query := fun strict t => do
  let (b,k,op) ← localCode e t <|> primitive t <|> update e t
  pure ⟨strict,b,k,op⟩

end JsProof.Test262.SmStrictWrites
