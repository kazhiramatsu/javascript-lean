import Test262AssignmentVariableSyntax

/-!
Consume complete assignments and comparisons. Reject unchecked parts
of diagnostic throw statements, even though the checker proves those
branches are unreachable. Await is a Script binding here.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentVariable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound.Env (Record Context Resolves resolve_iff)
open Objects.Compound.Property (Expression)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd)

def binding (t : Tokens) : Option (String × Tokens) := do
  let (s,t) ← word t
  guard (Realm.scriptIdentifier s || s == "await")
  return (s,t)

def allowed (s : Text) := !Realm.names.any (fun x => decide (GeneratorMeta.ascii x = s))

def target (t : Tokens) : Option (Target × Tokens) := do
  let (x,t) ← binding t
  if let some t := take [.dot] t then
    let (name,t) ← word t
    guard ((bytes name).head?.any idStart && (bytes name).all idPart)
    guard (allowed (GeneratorMeta.ascii name))
    return (.member x (str name),t)
  if let some t := take [.lb] t then
    let (index,t) ← match t with
      | ⟨.number n,_⟩::t => pure (num n,t)
      | ⟨.str k,_⟩::t => do guard (allowed k); pure (Value.primitive (.text k),t)
      | _ => none
    return (.member x index,← take [.rb] t)
  return (.binding x,t)

def atom (t : Tokens) : Option (Atom × Tokens) := do
  if let some (v,t) := literal t then return (.literal v,t)
  if let some t := take [.word "new",.word "Object",.lp,.rp] t then return (.construct,t)
  if let some t := take [.lc] t then
    let (fields,t) ← ObjectBox.Read.fields (t.length+1) t
    return (.fields fields,t)
  let (ref,t) ← target t
  return (.read ref,t)

def lhs (t : Tokens) : Option (Target × Tokens) := do
  if let some t := take [.lp] t then
    let (p,t) ← target t
    return (p,← take [.rp] t)
  target t

def expr : Nat → Reader Expr
  | 0,_ => none
  | fuel+1,t => do
    if let some (place,u) := lhs t then
      if let some u := take [.eq] u then
        let (inner,t) ← expr fuel u
        return (⟨place::inner.targets,inner.value⟩,t)
    if let some t := take [.lp] t then
      let (inner,t) ← expr fuel t
      return (inner,← take [.rp] t)
    let (a,t) ← atom t
    return (⟨[],a⟩,t)

def term (t : Tokens) := expr (t.length+1) t

def diagnostic (ts : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] ts
  sameLine t
  let (_,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t)
  if let some t := take [.plus,.lp] t then
    let (_,t) ← term t
    return ← take [.rp,.rp,.semi] t
  take [.rp,.semi] t

def branch (t : Tokens) : Option (Command × Tokens) := do
  let (a,t) ← term (← take [.word "if",.lp] t)
  let (how,t) ← if let some t := take [.word "!=="] t then pure (Comparison.strict,t)
    else do pure (Comparison.distinct,← take [.same] t)
  let (b,t) ← term t
  let t ← diagnostic (← take [.rp,.lc] t)
  return (.compare how a b,← take [.rc] t)

def command (ts : Tokens) : Option (List Command × Tokens) := do
  if let some t := take [.word "var"] ts then
    let (x,t) ← binding t
    if let some t := take [.eq] t then
      let (e,t) ← term t
      return ([.declare x (some e)],← take [.semi] t)
    return ([.declare x none],← take [.semi] t)
  if let some (c,t) := branch ts then
    if let some t := take [.word "else",.lc] t then
      let (d,t) ← branch t
      return ([c,d],← take [.rc] t)
    return ([c],t)
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    let (a,t) ← term t
    let (b,t) ← term (← take [.comma] t)
    return ([.compare .same a b],← assertionEnd t)
  let (e,t) ← term ts
  guard (!e.targets.isEmpty)
  return ([.effect e],← take [.semi] t)

def commands : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | _+1,[] => some []
  | fuel+1,t => do
    let (cs,t) ← command t
    return cs ++ (← commands fuel t)

def caught (t : Tokens) : Option Fault := do
  let (x,t) ← Compound.Read.binding t
  let (y,t) ← Compound.Read.binding (← take [.eq] t)
  let t ← diagnostic (← take [.semi] t)
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.lp,.word "e",
    .word "instanceof",.word "ReferenceError",.rp,.word "!==",.word "true",.rp,.lc] t
  let [] ← take [.rc,.rc] (← diagnostic t) | none
  return .rhs x y
end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := ProtoRealm.Read.take [.word "try",.lc] ts then
    return .fault (← Read.caught t)
  if let some t := CompoundMissing.Read.callback ts then
    let (.member name k,t) ← Read.target t | none
    guard (Realm.scriptIdentifier name)
    let (v,t) ← ObjectBox.Read.literal (← ProtoRealm.Read.take [.eq] t)
    let [] ← ProtoRealm.Read.take [.semi,.rc,.rp,.semi] t | none
    return .fault (.base name k v)
  let cs ← Read.commands (ts.length+1) ts
  guard (!cs.isEmpty)
  return .steps cs
end JsProof.Test262.AssignmentVariable
