import Test262ClassFieldValueSyntax

/-!
Parse fields and observations in source order. The only private name
is #field. Any reference to it requires exactly one declaration in the
whole body. The lexer preserves line terminators for ASI and arrows.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldValue
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)
open FunctionMetadata (ascii)
open Objects.ClassDefinition (Defined)

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine)
open ClassDefault.Read (same)
open ClassPrivateMembers.Read (literal)
open ObjectBox.Read (assertionEnd)

def fieldEnd (t : Tokens) : Option Tokens := do
  if let some tail := take [.semi] t then return tail
  match t with
  | ⟨.rc,_⟩::_ => return t
  | ⟨.word "static",true⟩::_ => return t
  | _ => none

def methodBody (t : Tokens) : Option (Body × Tokens) := do
  let t ← take [.word "return"] t
  sameLine t
  if let some t := take [.word "this",.dot,.word "#",.word "field",.semi,.rc] t then
    return (.readPrivate,t)
  let (d,t) ← literal t
  return (.result d,← take [.semi,.rc] t)

def item (t : Tokens) : Option (Item × Tokens) := do
  let stat := take [.word "static"] t
  let t := stat.getD t
  let secret := take [.word "#"] t
  let (name,t) ← label (secret.getD t)
  if let some t := take [.lp,.rp,.lc] t then
    guard (!secret.isSome)
    let (body,t) ← methodBody t
    return (⟨stat.isSome,.method name body⟩,(take [.semi] t).getD t)
  guard (!secret.isSome || name == "field")
  let (value,t) ← input (← take [.eq] t)
  return (⟨stat.isSome,.field secret.isSome name value⟩,← fieldEnd t)

def items : Nat → Tokens → Option (List Item × Tokens)
  | 0,_ => none
  | n+1,t => do
    if (take [.rc] t).isSome then return ([],t)
    let (x,t) ← item t
    let (xs,t) ← items n t
    return (x::xs,t)

def receiver : Reader Bool
  | ⟨.word "C",_⟩::t => some (true,t)
  | ⟨.word "c",_⟩::t => some (false,t)
  | _ => none

def place (t : Tokens) : Option (Bool × String × Tokens) := do
  let (stat,t) ← receiver t
  let (name,t) ← label (← take [.dot] t)
  return (stat,name,t)

def attributeKey (t : Tokens) : Option (Option String × Tokens) := do
  if let some t := take [.dot] t then
    let (m,t) ← word t
    guard (m == "length" || m == "name")
    return (some m,t)
  return (none,t)

def expected (t : Tokens) : Option (Expected × Tokens) := do
  if let some (stat,t) := receiver t then return (.receiver stat,t)
  let (d,t) ← literal t
  return (.literal d,t)

def command (t : Tokens) : Option (Command × Tokens) := do
  if let some t := same t then
    let (stat,name,t) ← place t
    let call := take [.lp,.rp] t
    let (m,t) ← attributeKey (call.getD t)
    let (want,t) ← expected (← take [.comma] t)
    return (.same ⟨stat,name,call.isSome,m⟩ want,← assertionEnd t)
  let (stat,name,t) ← place t
  return (.call stat name,← take [.lp,.rp,.semi] t)

def commands : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (cmd,t) ← command t
    return cmd::(← commands n t)
end Read

def wellScoped (members : List Item) :=
  let declarations := members.filter Item.secret
  decide (declarations.length ≤ 1) && (!members.any Item.needsSecret || !declarations.isEmpty)

def parse (t : Tokens) : Option Program := do
  let (expr,t) ← ClassPrivateMembers.Read.start t
  let (items,t) ← Read.items 16 t
  guard (!items.isEmpty && wellScoped items)
  let t ← ClassPrivateMembers.Read.finish expr t
  let construct := ProtoRealm.Read.take [.word "let",.word "c",.eq,.word "new",
    .word "C",.lp,.rp,.semi] t
  let checks ← Read.commands 24 (construct.getD t)
  guard (checks.any fun | .same .. => true | _ => false)
  return ⟨expr,items,construct.isSome,checks⟩

theorem parsed_scope {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (p.members.filter Item.secret).length ≤ 1 ∧
      (p.members.any Item.needsSecret = true → (p.members.filter Item.secret).isEmpty = false) := by
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,checked,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,done⟩ := unpack ok
  cases done
  obtain ⟨_,scope⟩ := Bool.and_eq_true _ _ |>.mp (guarded checked)
  obtain ⟨bound,valid⟩ := Bool.and_eq_true _ _ |>.mp scope
  refine ⟨of_decide_eq_true bound,?_⟩
  intro needed
  rw [needed] at valid
  have rule {b : Bool} : (!true || !b) = true → b = false := by cases b <;> decide
  exact rule valid
end JsProof.Test262.ClassFieldValue
