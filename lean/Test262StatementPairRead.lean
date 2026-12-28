import Test262ArrowBindingsRead
import Test262BlockAbruptSequence
import Test262EvalResultTransfer
import ObjectGlobalBinding

/-!
ES2025 §14.2. Adjacency after a closing brace. An empty block is a statement, while the arrow expression and comma occupy distinct grammar levels. Return and arrow line restrictions are checked by the existing arrow reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPair
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)

inductive Head where
  | block
  | labelled (n : Nat)
  | fn
  | cls
  deriving Lean.ToExpr

inductive Last where
  | array (element : Option Nat)
  | arrow (block : Bool) (n : Nat)
  | comma (discarded returned : Nat)
  | block
  | labelled (n : Nat)
  | bindings (n : Nat)
  deriving Lean.ToExpr

structure Program where
  first : Head
  last : Last
  deriving Lean.ToExpr

abbrev lex := ArrowBindings.lex

namespace Read

def first : Reader Head
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => some (.block,t)
  | ⟨.lc,_⟩ :: t => do
    let (n,t) ← numberToken (← take [.word "length",.colon] t)
    pure (.labelled n,← take [.rc] t)
  | ⟨.word "function",_⟩ :: t => do
    pure (.fn,← take [.word "fn",.lp,.rp,.lc,.rc] t)
  | ⟨.word "class",_⟩ :: t => do
    pure (.cls,← take [.word "C",.lc,.rc] t)
  | _ => none

def arrow (t : Tokens) : Option Last := do
  let (d,t) ← ArrowBindings.Read.definition t
  match d,t with
  | ⟨.empty,.give (.atom (.natural n))⟩,[⟨.semi,_⟩] => some (.arrow true n)
  | ⟨.empty,.concise (.atom (.natural n))⟩,[⟨.semi,_⟩] => some (.arrow false n)
  | ⟨.empty,.concise (.atom (.natural n))⟩,[⟨.comma,_⟩,⟨.number m,_⟩,⟨.semi,_⟩] =>
    some (.comma n m)
  | _,_ => none

def last : Tokens → Option Last
  | [⟨.lc,_⟩,⟨.rc,_⟩] => some .block
  | ⟨.lc,_⟩ :: t => do
    let (n,t) ← numberToken (← take [.word "x",.colon] t)
    let [] ← take [.rc,.semi] t | none
    pure (.labelled n)
  | ⟨.word "let",_⟩ :: t => do
    let (n,t) ← numberToken (← take [.word "a",.comma,.word "b",.eq] t)
    let [] ← take [.comma,.word "c",.semi,.word "b",.semi] t | none
    pure (.bindings n)
  | [⟨.lb,_⟩,⟨.rb,_⟩,⟨.semi,_⟩] => some (.array none)
  | [⟨.lb,_⟩,⟨.number n,_⟩,⟨.rb,_⟩,⟨.semi,_⟩] => some (.array (some n))
  | t => arrow t

end Read

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← Read.first ts
  pure ⟨a,← Read.last t⟩

theorem parse_iff {ts p} : parse ts = some p ↔
    ∃ t, Read.first ts = some (p.first,t) ∧ Read.last t = some p.last := by
  constructor
  · intro ok
    obtain ⟨⟨x,t⟩,a,ok⟩ := unpack ok
    obtain ⟨y,b,ok⟩ := unpack ok
    cases ok
    exact ⟨t,a,b⟩
  · rintro ⟨_,a,b⟩
    exact repack a (repack b rfl)

end JsProof.Test262.StatementPair
