import Test262ReferenceLineageChain
import Test262ReferenceLineageKinds
import Test262ReferenceLineageClosed
import Test262ReferenceDeleteRead

/-!
Ordered affirmative and negative conditions retain their source polarity. Negation of instanceof needs grouping. Replacing comparisons, constructors, return paths or the empty catch body cannot silently prove the original assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceLineage
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open Objects
open ReferenceFields (World get write hooks)

open ComputedReserved.Read (take)
open RelationOrder.Read (string noLine notEqual)
open ReferenceDelete.Read (diagnostic semi)

abbrev Tokens := RelationOrder.Tokens
def lex := RelationOrder.lex

inductive Program where
  | replace (expects : List Bool)
  | brands (expects : List Bool)
  | pair | math | closed
  deriving Lean.ToExpr, DecidableEq

namespace Read

def expected : Tokens → Bool × Tokens
  | .standard ⟨.bang,_⟩::t => (true,t)
  | ts => (false,ts)

def name : Owner → List Runtime.Lexeme
  | .base => [.word "Object",.dot,.word "prototype"]
  | .foo => [.word "FooObj",.dot,.word "prototype"]
  | .other => [.word "protoObj"]

def probe (o : Owner) (x : String) (ts : Tokens) (first := false) : Option (Bool × Tokens) := do
  let (neg,t) := expected (← take [.word "if",.lp] ts)
  let expression := name o ++ [.dot,.word "isPrototypeOf",.lp,.word x,.rp]
  let t ← take expression t
  let suffix := if first then [] else [.plus,.lp] ++ expression ++ [.rp]
  pure (neg,← semi (← diagnostic suffix t))

def simple := take [.word "var",.word "__obj",.eq,.lc,.rc,.semi]

def replacement (ts : Tokens) : Option (Program × Tokens) := do
  let (a,t) ← probe .base "__obj" (← simple ts) true
  let t ← take [.word "var",.word "protoObj",.eq,.lc,.rc,.semi,.word "function",
    .word "FooObj",.lp,.rp,.lc,.rc,.semi] t
  let t ← take [.word "var",.word "obj__",.eq,.word "new",.word "FooObj",.semi] t
  let (b,t) ← probe .base "obj__" t
  let (c,t) ← probe .foo "obj__" t
  let (d,t) ← probe .other "obj__" t
  let t ← take [.word "FooObj",.dot,.word "prototype",.eq,.word "protoObj",.semi] t
  let (e,t) ← probe .other "obj__" t
  let t ← take [.word "var",.word "__foo",.eq,.word "new",.word "FooObj",.semi] t
  let (f,t) ← probe .base "__foo" t
  let (g,t) ← probe .foo "__foo" t
  let (i,t) ← probe .other "__foo" t
  pure (.replace [a,b,c,d,e,f,g,i],t)

def brand (b : Brand) (ts : Tokens) : Option (Bool × Tokens) := do
  let (neg,t) := expected (← take [.word "if",.lp] ts)
  let t ← if neg then take [.lp] t else some t
  let t ← take [.word "__obj",.word "instanceof",.word b.label] t
  let t ← if neg then take [.rp] t else some t
  let t ← diagnostic [.plus,.lp,.lp,.word "__obj",.word "instanceof",
    .word b.label,.rp,.rp] t
  pure (neg,t)

def each : List Brand → Tokens → Option (List Bool × Tokens)
  | [],t => some ([],t)
  | b::bs,t => do
    let (x,t) ← brand b t
    let (xs,t) ← each bs t
    pure (x::xs,t)

def instances (ts : Tokens) : Option (Program × Tokens) := do
  let (xs,t) ← each brands (← simple ts)
  pure (.brands xs,t)

def constructor (x : String) (b : Brand) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word x,.eq,.word "new",.word b.label,.semi,.word "if",.lp,
    .word x,.dot,.word "constructor"] ts
  let t ← take [.word b.label] (← notEqual t)
  diagnostic [.plus,.lp,.word x,.dot,.word "constructor",.rp] t

def pair (ts : Tokens) : Option (Program × Tokens) := do
  let t ← constructor "objInstance" .object ts
  pure (.pair,← constructor "numInstance" .number t)

def math (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] ts
  pure (.math,← take [.word "var",.word "objMath",.eq,.word "new",.word "Math",.semi,
    .rc,.rp,.semi] t)

def closed (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "var",.word "x",.eq,.word "Object",.dot,.word "preventExtensions",
    .lp,.lc,.rc,.rp,.semi] ts
  let t ← take [.word "var",.word "y",.eq,.lc,.rc,.semi,.word "try",.lc] t
  let t ← take [.word "x",.dot,.word "__proto__",.eq,.word "y",.semi,.rc,.word "catch",
    .lp,.word "err",.rp,.lc,.rc] t
  let t ← take [.word "if",.lp,.word "Object",.dot,.word "getPrototypeOf",.lp,.word "x",.rp] t
  let t ← take [.word "Object",.dot,.word "prototype"] (← notEqual t)
  pure (.closed,← diagnostic [] t)

def script (ts : Tokens) : Option (Program × Tokens) :=
  match ts with
  | .standard ⟨.word "assert",_⟩::_ => math ts
  | .standard ⟨.word "var",_⟩::.standard ⟨.word "__obj",_⟩::_ =>
    replacement ts <|> instances ts
  | .standard ⟨.word "var",_⟩::.standard ⟨.word "x",_⟩::_ => closed ts
  | _ => pair ts

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,t⟩,read,ok⟩ := unpack ok
    cases t <;> cases ok
    exact read
  · intro read
    exact repack read rfl

end JsProof.Test262.ReferenceLineage
