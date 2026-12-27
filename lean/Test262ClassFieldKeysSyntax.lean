import Test262ClassProcess
import Test262ClassScheduleRead

/-!
A closed class header introduces either a log array and an optional
Symbol, or a group of conversion objects whose methods close over
immutable primitive bindings. Computed occurrences remain expressions
until the class name-capture phase.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put lookup)
open Objects.ClassDefinition (Field Pending Captured Filled)
open ClassProcess (Site Runner)
open Classes.Fields (Scalar)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Label where
  | text (units : Text)
  | ref (slot : String)
  deriving Repr, Lean.ToExpr

inductive FunctionBody where
  | skip | fail | yieldKey (value : Label)
  deriving Repr, Lean.ToExpr

structure Methods where
  exotic : Option FunctionBody
  toString : FunctionBody
  valueOf : FunctionBody
  deriving Repr, Lean.ToExpr

inductive Setup where
  | log (symbol : Bool)
  | convert (symbols : Bool) (first second third : Methods)
  deriving Repr, Lean.ToExpr

inductive Expression where
  | key (name : Label)
  | push (entry result : Text)
  | natural (value : Nat)
  deriving Repr, Lean.ToExpr

abbrev Item := Field Expression

structure Probe where
  onPrototype : Label
  onClass : Label
  onInstance : Label
  value : Scalar
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  expression : Bool
  items : List Item
  probes : List Probe
  compare : Option (List Text)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take Reader)
open ProxyOrigin.Read (sameLine)
open ClassSchedule.Read (text wordOf classHead endClass attributes)
open ClassDefault.Read (natural)

def label (t : Tokens) : Option (Label × Tokens) := do
  if let some (s,t) := text t then return (.text s,t)
  let (x,t) ← wordOf ["s1","s2","s3","y"] t
  return (.ref x,t)

def method (t : Tokens) : Option (FunctionBody × Tokens) := do
  if let some t := take [.word "undefined"] t then return (.skip,t)
  if let some t := take [.word "err"] t then return (.fail,t)
  let t ← take [.word "function",.lp,.rp,.lc,.word "return"] t
  sameLine t
  let (k,t) ← label t
  return (.yieldKey k,← take [.semi,.rc] t)

def methods (x : String) (t : Tokens) : Option (Methods × Tokens) := do
  let t ← take [.word "var",.word x,.eq,.lc] t
  let ext := take [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.colon] t
  let (exotic,t) ← (match ext with
    | none => some (none,t)
    | some u => do
      let (f,u) ← method u
      return (some f,← take [.comma] u))
  let (showKey,t) ← method (← take [.word "toString",.colon] t)
  let (value,t) ← method (← take [.comma,.word "valueOf",.colon] t)
  return (⟨exotic,showKey,value⟩,← take [.rc,.semi] t)

def declare (name : String) := take
  [.word "var",.word name,.eq,.word "Symbol",.lp,.rp,.semi]

def setup (t : Tokens) : Option (Setup × Tokens) := do
  if let some t := take [.word "var",.word "x",.eq,.lb,.rb,.semi] t then
    let opt := declare "y" t
    return (.log opt.isSome,opt.getD t)
  let symbols := declare "s1" t
  let t ← match symbols with
    | none => some t
    | some u => do declare "s3" (← declare "s2" u)
  let t ← take [.word "var",.word "err",.eq,.word "function",.lp,.rp,.lc,.word "throw"] t
  sameLine t
  let t ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.semi] t
  let (a,t) ← methods "obj1" t
  let (b,t) ← methods "obj2" t
  let (c,t) ← methods "obj3" t
  return (.convert symbols.isSome a b c,t)

def fieldName (t : Tokens) : Option (Label × Tokens) := do
  if let some t := take [.word "y"] t then return (.text [121],t)
  if let some t := take [.str [121]] t then return (.text [121],t)
  let t ← take [.lb] t
  if let some (x,t) := wordOf ["obj1","obj2","obj3"] t then
    return (.ref x,← take [.rb] t)
  let (k,t) ← label t
  return (k,← take [.rb] t)

def init (t : Tokens) : Option (Expression × Tokens) := do
  if let some (n,t) := natural t then return (.natural n,t)
  let (message,t) ← text (← take [.lp,.word "x",.dot,.word "push",.lp] t)
  let (value,t) ← text (← take [.rp,.comma] t)
  return (.push message value,← take [.rp] t)

def fields : Nat → Reader (List Item)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (k,t) ← fieldName t
    let (e,t) ← init (← take [.eq] t)
    let (rest,t) ← fields n (← take [.semi] t)
    return (⟨false,.key k,e⟩::rest,t)

end Read
end JsProof.Test262.ClassFieldKeys
