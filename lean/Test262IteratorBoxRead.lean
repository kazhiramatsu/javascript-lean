import Test262IteratorBoxCollect

/-!
Compared cases are read independently of their expected values. The
numeric generator includes the contiguous >>> token and fixed shift
operand. The getter directive must be unescaped source text.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)

abbrev Tokens := Lex.Tokens
open GeneratorMeta (ascii)

def strictToken (raw : List Char) (t : Lex.Token) : Bool :=
  match t.kind with
  | .text s =>
    if s = ascii "use strict" then
      let part := (raw.drop t.pos).take 12
      part == bytes "'use strict'" || part == bytes "\"use strict\""
    else true
  | _ => true

def lexAll (s : String) : Result Tokens := do
  let ts ← IteratorStream.lexAll s
  if ts.all (strictToken (bytes s)) then return ts
  reject "syntax" "unsupported escaped directive"

structure NumberTest where
  value : Number
  expected : List Datum
  deriving Repr, Lean.ToExpr

inductive Literal where
  | numeric (n : Number)
  | string (s : Text)
  deriving Repr, Lean.ToExpr

def Literal.value : Literal → Datum
  | .numeric n => .number n
  | .string s => .text s

structure Probe where
  value : Text
  expected : Datum
  deriving Repr, Lean.ToExpr

inductive Program where
  | flat (g : Source) (setup : Option NumberTest) (rejected accepted : Literal) (xs : List Datum)
  | from (g : Source) (setup : NumberTest) (rejected : Number) (boxed : NumberTest)
      (s : Text) (xs : List Datum) (primitive object : Probe)
  deriving Repr, Lean.ToExpr

namespace Read

open IteratorFrom.Read (source close attempt expected compare collect fromCall)
open IteratorStream.Read (checkStart)

def shift (t : Tokens) : Option Tokens := do
  let ⟨.word ">",i,_⟩::⟨.word ">",j,_⟩::⟨.word ">",k,_⟩::t := t | none
  guard (decide (j = i+1) && decide (k = j+1))
  return t

def setup : Reader NumberTest := fun t => do
  let t ← take [.word "Number",.dot,.word "prototype",.lb,.word "Symbol",.dot,.word "iterator",
    .rb,.eq,.word "function",.word "*",.lp,.rp,.lc,.word "let",.word "i",.eq,.decimal 0,.semi,
    .word "let",.word "target",.eq,.word "this"] t
  let t ← take [.decimal 0,.semi,.word "while",.lp,.word "i",.word "<",.word "target",.rp,
    .lc,.word "yield"] (← shift t)
  let ⟨_,_,false⟩::_ := t | none
  let t ← take [.word "i",.semi,.word "++",.word "i",.semi,.rc,.rc,.semi] t
  let (n,t) ← number (← collect t)
  let (xs,t) ← expected (← take [.rp] t)
  return (⟨n,xs⟩,t)

def flatCall := take [.word "g",.lp,.rp,.dot,.word "flatMap",.lp,.word "v",.arrow]

def literal (numeric : Bool) : Reader Literal := fun t => do
  if numeric then
    let (n,t) ← number t
    return (.numeric n,t)
  let (s,t) ← text t
  return (.string s,t)

def construct (name : String) := take [.word "new",.word name,.lp]

def flat (g : Source) (num : Option NumberTest) (t : Tokens) : Option Program := do
  let t ← take [.word "for",.lp,.word "let",.word "unused",.word "of"] (← attempt "TypeError" t)
  let (x,t) ← literal num.isSome (← flatCall t)
  let t ← close (← take [.rp,.rp,.semi,.rc] t)
  let t ← flatCall (← take [.word "let",.word "iter",.eq] t)
  let (y,t) ← literal num.isSome (← construct (if num.isSome then "Number" else "String") t)
  let (xs,[]) ← expected (← take [.word "iter",.rp] (← collect (← take [.rp,.rp,.semi] t))) | none
  return .flat g num x y xs

def observe := take [.word "const",.word "originalStringIterator",.eq,.word "String",
  .dot,.word "prototype",.lb,.word "Symbol",.dot,.word "iterator",.rb,.semi,.word "let",
  .word "observedType",.semi,.word "Object",.dot,.word "defineProperty",.lp,.word "String",
  .dot,.word "prototype",.comma,.word "Symbol",.dot,.word "iterator",.comma,.lc,.word "get",
  .lp,.rp,.lc,.str (ascii "use strict"),.semi,.word "observedType",.eq,.word "typeof",.word "this",
  .semi,.word "return",.word "originalStringIterator",.semi,.rc,.rc,.rp,.semi]

def probe (boxed : Bool) : Reader Probe := fun t => do
  let t ← fromCall t
  let (s,t) ← text (← (if boxed then construct "String" t else some t))
  let t ← if boxed then take [.rp] t else some t
  let (v,t) ← datum (← take [.word "observedType",.comma] (← checkStart (← take [.rp,.semi] t)))
  return (⟨s,v⟩,← close t)

def wrap (g : Source) (num : NumberTest) (t : Tokens) : Option Program := do
  let (n,t) ← number (← fromCall (← attempt "TypeError" t))
  let t ← close (← take [.rp,.semi,.rc] t)
  let (m,t) ← number (← construct "Number" (← fromCall (← collect t)))
  let (values,t) ← expected (← take [.rp,.rp,.rp] t)
  let (s,t) ← text (← fromCall (← collect t))
  let (xs,t) ← expected (← take [.rp,.rp] t)
  let (raw,t) ← probe false (← observe t)
  let (obj,[]) ← probe true t | none
  return .from g num n ⟨m,values⟩ s xs raw obj

end Read

def parse (t : Tokens) : Option Program := do
  let (g,t) ← IteratorFrom.Read.source "g" t
  if let some (n,t) := Read.setup t then Read.flat g (some n) t <|> Read.wrap g n t
  else Read.flat g none t
end JsProof.Test262.IteratorBox
