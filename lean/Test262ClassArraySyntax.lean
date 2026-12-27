import Test262ClassBuild
import Test262IntrinsicOwnMaterialize
import Test262ObjectBoxEffects
import ObjectArrayEnds

/-!
Derived Array constructors, ordinary observations, compareArray and
mutations. Explicit constructors have a fixed number of formals, so
super can drop extra arguments or forward undefined for missing ones.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassArray
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assign (indexKey lengthKey)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Form where
  | implicit | single | two
  deriving Repr, Lean.ToExpr

inductive Command where
  | create (name : String) (args : List V)
  | same (name : String) (k : Key) (v : V)
  | compare (name : String) (values : List V)
  | push (name : String) (value : V)
  | resize (name : String) (size : Nat)
  | snapshot (name : String)
  deriving Repr, Lean.ToExpr

def Command.compares : Command → Bool
  | .compare .. => true
  | _ => false

def Command.test : Command → Bool
  | .compare .. | .same .. => true
  | _ => false

structure Program where
  name : String
  form : Form
  commands : List Command
  deriving Repr, Lean.ToExpr

def Program.compare (p : Program) := p.commands.any Command.compares

namespace Read
open ProtoRealm.Read (take word Reader)
open ClassDefault.Read (same natural)
open ProxyOrigin.Read (literal)
open ObjectBox.Read (assertionEnd)

def array : Reader String := fun t => do
  let (x,t) ← word t
  guard (["sub","arr","a1","a2","a3"].contains x)
  return (x,t)

def form (t : Tokens) : Option (Form × Tokens) := do
  if let some t := take [.rc] t then return (.implicit,t)
  let t ← take [.word "constructor",.lp,.word "a"] t
  let second := take [.comma,.word "b"] t
  let t ← take [.rp,.lc,.word "super",.lp,.word "a"] (second.getD t)
  let t ← take (if second.isSome then [.comma,.word "b"] else []) t
  return (if second.isSome then .two else .single,← take [.rp,.semi,.rc,.rc] t)

def sequence (stop : Lexeme) : Nat → Reader (List V)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [stop] t then return ([],t)
    let (v,t) ← literal t
    if let some t := take [stop] t then return ([v],t)
    let (vs,t) ← sequence stop n (← take [.comma] t)
    return (v::vs,t)

def create (cls : String) (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← array (← take [.word "var"] t)
  let (args,t) ← sequence .rp 10 (← take [.eq,.word "new",.word cls,.lp] t)
  return (.create x args,← take [.semi] t)

def snapshot (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← array (← take [.word "var",.word "arrDesc",.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp] t)
  return (.snapshot x,← take [.comma,.str (GeneratorMeta.ascii "length"),.rp,.semi] t)

def property (t : Tokens) : Option (String × Key × Tokens) := do
  if let some t := take [.word "arrDesc",.dot] t then
    let (x,t) ← word t
    guard (["writable","enumerable","configurable","value"].contains x)
    return ("arrDesc",key x,t)
  let (x,t) ← array t
  if let some t := take [.dot,.word "length"] t then return (x,lengthKey,t)
  let (i,t) ← natural (← take [.lb] t)
  guard (i < Arrays.maxLength)
  return (x,indexKey i,← take [.rb] t)

def assertion (t : Tokens) : Option (Command × Tokens) := do
  let (name,k,t) ← property (← same t)
  let (v,t) ← literal (← take [.comma] t)
  return (.same name k v,← assertionEnd t)

def compare (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← array (← take [.word "assert",.dot,.word "compareArray",.lp] t)
  let (vs,t) ← sequence .rb 10 (← take [.comma,.lb] t)
  return (.compare x vs,← assertionEnd t)

def mutation (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← array t
  if let some t := take [.dot,.word "push",.lp] t then
    let (v,t) ← literal t
    return (.push x v,← take [.rp,.semi] t)
  let (n,t) ← natural (← take [.dot,.word "length",.eq] t)
  guard (n ≤ Arrays.maxLength)
  return (.resize x n,← take [.semi] t)

def commands (cls : String) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← create cls t <|> snapshot t <|> assertion t <|> compare t <|> mutation t
    return x::(← commands cls n t)
end Read

def parse (t : Tokens) : Option Program := do
  let (name,t) ← ProtoRealm.Read.word (← ProtoRealm.Read.take [.word "class"] t)
  guard (["Sub","Ar"].contains name)
  let (ctor,t) ← Read.form (← ProtoRealm.Read.take [.word "extends",.word "Array",.lc] t)
  let commands ← Read.commands name 28 t
  guard (commands.any Command.test)
  return ⟨name,ctor,commands⟩
end JsProof.Test262.ClassArray
