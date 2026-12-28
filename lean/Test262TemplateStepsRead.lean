import Test262TemplateStepsOrder
import Test262TemplateStepsObserve

/-!
Read the complete Script. A newline before a slash is allowed in a
multiplicative expression. A line terminator between an identifier and
its postfix increment is disallowed, including inside a comment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateSteps
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open TemplateExpressions
open Compound.ArithmeticNumber (sum quotient)
open ArrowBindings (Store)

inductive Program where
  | division (ps : List Division.Probe)
  | order (p : Order.Case)
  deriving Repr, Lean.ToExpr

abbrev lex := TemplateValues.lex

namespace Read
open ArrowBindings.Read (assertion many)

def natural : Reader Nat := fun ts => do
  let (n,t) ← numberToken ts
  guard (n ≤ 9007199254740991)
  pure (n,t)

def more : Nat → Reader (List Nat)
  | 0,_ => none
  | n+1,⟨.word "/",_⟩::ts => do
    let (d,t) ← natural ts
    let (ds,t) ← more n t
    pure (d::ds,t)
  | _+1,t => some ([],t)

def divided : Reader Division.Term := fun ts => do
  let (l,t) ← TemplateExpressions.Read.text TemplateExpressions.Read.simple ts
  let (d,t) ← natural (← take [.word "/"] t)
  let (ds,t) ← more (t.length+1) t
  pure (⟨l,d,ds⟩,t)

def term : Reader Division.Term
  | ⟨.lp,_⟩::ts => do
    let (q,t) ← divided ts
    pure (q,← take [.rp] t)
  | ts => divided ts

def expected : Reader V
  | ⟨.word "NaN",_⟩::ts => some (.primitive (.number .nan),ts)
  | ts => do
    let (n,t) ← natural ts
    pure (num n,t)

def variableName : Reader String
  | ⟨.word "var",_⟩::⟨.word name,_⟩::ts => do
    guard (["a","b","c","d","e","f"].contains name)
    pure (name,← take [.eq] ts)
  | _ => none

def probe : Reader Division.Probe := fun ts => do
  let (name,t) ← variableName ts
  let (x,y,t) ← match t with
    | ⟨.lb,_⟩::t => do
      let (x,t) ← term t
      let (y,t) ← term (← take [.comma] t)
      pure (x,some y,← take [.rb] t)
    | t => do
      let (x,t) ← term t
      pure (x,none,t)
  let t ← take [.word name] (← assertion (← take [.semi] t))
  let t ← if y.isSome then
      take [.lb,.number 0,.rb,.plus,.word name,.lb,.number 1,.rb] t
    else pure t
  let (want,t) ← expected (← take [.comma] t)
  let (_,t) ← textToken (← take [.comma] t)
  pure (⟨name,x,y,want⟩,← take [.rp,.semi] t)

def update : Reader String := fun ts => do
  let t ← AsyncFromSync.start "i" ts
  pure ("i",← take [.increment] t)

def compare (name : String) : Reader Nat := fun ts => do
  let (n,t) ← natural (← take [.word name,.comma] (← assertion ts))
  pure (n,← take [.rp,.semi] t)

def order : Reader Order.Case := fun ts => do
  let t ← take [.word "var",.word "tag",.eq,.word "function",.lp,.word "templateObject",
    .comma,.word "a",.comma,.word "b",.comma,.word "c",.rp,.lc] ts
  let t ← take [.increment,.semi] (← AsyncFromSync.start "callCount" t)
  let (a,t) ← compare "a" t
  let (b,t) ← compare "b" t
  let (c,t) ← compare "c" t
  let t ← take [.rc,.semi,.word "var",.word "i",.eq,.number 0,.semi,
    .word "var",.word "callCount",.semi] t
  let (first,t) ← TemplateExpressions.Read.text update (← assertion t)
  let (s,t) ← textToken (← take [.comma] t)
  let t ← take [.rp,.semi,.word "i",.eq,.number 0,.semi,.word "callCount",.eq,
    .number 0,.semi,.word "tag"] t
  let (second,t) ← TemplateValues.Read.literal update t
  guard (second.rest.length = 3)
  let (count,t) ← compare "callCount" (← take [.semi] t)
  pure (⟨first,s,second,[num a,num b,num c],count⟩,t)

def script : Reader Program
  | ts@(⟨.word "var",_⟩::⟨.word "tag",_⟩::_) => do
    let (p,t) ← order ts
    pure (.order p,t)
  | ts => do
    let (ps,t) ← many probe (ts.length+1) ts
    pure (.division ps,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

end JsProof.Test262.TemplateSteps
