import Test262KeyedInsertGate

/-!
Parse the exact supported property and constructor helper calls, keeping
the owner, operation, expected values and descriptor flags. An explicit
receiver test uses a separate complete statement grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedInsert
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base State)
open ObjectBox (World)

open KeyedShape (Helper)

inductive Program where
  | metadata (site : Site) (claim : Claim)
  | constructor (site : Site) (answer : Bool) (args : ListExpr)
  | gates (commands : List Command)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Helper
  | .metadata .. => .property
  | .constructor .. => .construct
  | .gates .. => .bare

namespace Read
open KeyedTable.Read (Reader take text word kind datum label leaf base)
open KeyedShape.Read (boolean)

def operation : Reader Keyed.Insert.Op := fun t => do
  let (x,t) ← word t
  match x with
  | "getOrInsert" => return (.direct,t)
  | "getOrInsertComputed" => return (.computed,t)
  | _ => none

def owner : Reader Owner := fun t => do
  let (b,t) ← kind t
  return (← asOwner b,← take [.dot,.word "prototype"] t)

def site : Reader Site := fun t => do
  let (o,t) ← owner t
  let (m,t) ← operation (← take [.dot] t)
  return (⟨o,m⟩,t)

def named : Reader Site := fun t => do
  let (o,t) ← owner t
  let (s,t) ← text (← take [.comma] t)
  let op ← if s = GeneratorMeta.ascii "getOrInsert" then some Keyed.Insert.Op.direct else
    if s = GeneratorMeta.ascii "getOrInsertComputed" then some Keyed.Insert.Op.computed else none
  return (⟨o,op⟩,t)

def flags (expected : Site) (t : Tokens) : Option Checks := do
  let (actual,t) ← site (← take [.comma,.lc,.word "value",.colon] t)
  guard (decide (actual = expected))
  let (w,t) ← boolean (← take [.comma,.word "writable",.colon] t)
  let (e,t) ← boolean (← take [.comma,.word "enumerable",.colon] t)
  let (c,t) ← boolean (← take [.comma,.word "configurable",.colon] t)
  let [] ← take [.rc,.rp,.semi] ((take [.comma] t).getD t) | none
  return ⟨w,e,c⟩

def own (t : Tokens) : Option Program := do
  let (a,t) ← site (← take [.word "verifyProperty",.lp] t)
  let (p,t) ← text (← take [.comma] t)
  guard (decide (p = GeneratorMeta.ascii "name" ∨ p = GeneratorMeta.ascii "length"))
  return .metadata a (.own p (← KeyedShape.Read.probe t))

def ordinary (t : Tokens) : Option Program := do
  let (a,t) ← site (← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof"] t)
  let (answer,t) ← datum (← take [.comma] t)
  let (b,t) ← named (← take [.semi,.word "verifyProperty",.lp] (← label t))
  guard (decide (a = b))
  return .metadata a (.ordinary answer (← flags a t))

def primordial (t : Tokens) : Option Program := do
  let (a,t) ← named (← take [.word "verifyPrimordialCallableProperty",.lp] t)
  let (n,t) ← text (← take [.comma] t)
  let (.number length,t) ← datum (← take [.comma] t) | none
  return .metadata a (.primordial (.text n) (.number length) (← flags a t))

def argument : Reader Argument := fun t => do
  if let some t := take [.lp,.rp,.arrow] t then
    let (d,t) ← datum t
    return (.arrow d,t)
  let (v,t) ← leaf t
  return (.leaf v,t)

def globalVar : Reader Var := fun t => do
  let (x,t) ← KeyedTable.Read.name (← take [.word "var"] t)
  let (b,t) ← kind (← take [.eq,.word "new"] t)
  return (⟨x,b⟩,← take [.lp,.rp,.semi] t)

def host : Reader Var := fun t => do
  let (keyword,t) ← word t
  guard (keyword == "var" || keyword == "let")
  let (x,t) ← KeyedTable.Read.name t
  let (b,t) ← kind (← take [.eq,.word "new"] t)
  return (⟨x,b⟩,← take [.lp,.rp,.semi] t)

def arguments : Reader ListExpr := fun t => do
  if let some t := take [.rp] t then return (.empty,t)
  let t ← take [.lc,.rc,.comma] t
  if let some t := take [.lp,.rp,.arrow] t then
    let (d,t) ← datum t
    return (.pair .blank (.arrow d),← take [.rp] t)
  let (d,t) ← datum t
  return (.pair .blank (.leaf (.literal d)),← take [.rp] t)

def constructor (t : Tokens) : Option Program := do
  let (a,t) ← site (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "isConstructor",.lp] t)
  let (answer,t) ← boolean (← take [.rp,.comma] t)
  let t ← take [.semi] (← label t)
  let outside := host t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .lp,.rp,.arrow,.lc] ((outside.map Prod.snd).getD t)
  let (v,t) ← match outside with
    | some (v,_) => some (v,t)
    | none => host t
  guard (decide (v.kind = a.owner.kind))
  let (args,t) ← arguments (← take [.word "new",.word v.name,.dot,.word a.op.label,.lp] t)
  let [] ← take [.semi,.rc,.rp,.semi] t | none
  return .constructor a answer args

def reject : Reader Command := fun t => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] t
  let inside := globalVar t
  let (src,t) ← leaf ((inside.map Prod.snd).getD t)
  guard ((match src with | .localVar _ | .proto _ => true | _ => false) : Bool)
  let (op,t) ← operation (← take [.dot] t)
  let (self,t) ← base (← take [.dot,.word "call",.lp] t)
  let (k,t) ← leaf (← take [.comma] t)
  let (v,t) ← argument (← take [.comma] t)
  let t ← take [.rp,.semi,.rc,.rp,.semi] t
  return (.reject ⟨inside.map Prod.fst,src,op,self,k,v⟩,t)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    if let some (varDecl,t) := globalVar t then return .bind varDecl::(← commands n t)
    let (c,t) ← reject t
    return c::(← commands n t)

def gates (t : Tokens) : Option Program := do
  let cs ← commands 32 t
  guard (cs.any fun c => match c with | .reject _ => true | _ => false)
  return .gates cs

end Read

def parse (t : Tokens) : Option Program :=
  Read.own t <|> Read.ordinary t <|> Read.primordial t <|> Read.constructor t <|> Read.gates t
end JsProof.Test262.KeyedInsert
