import Test262SmSuperDispatchRead
import ObjectProxyInvoke
import ObjectProxyQueries

/-!
A missing property and the correctly spelled Reflect.construct have distinct syntax and semantics. Both proxy cases require the exact arguments, trap branch, return boundaries and new operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperProxy
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)
open SmSuperDispatch (Form)
open Objects.Proxies
open FunctionNew (ordinary)

abbrev lex := SmClassEval.lex
abbrev scheme := SmClassEval.scheme
abbrev piece := SmClassEval.piece

inductive Method where | transcribed | construct
  deriving Lean.ToExpr

def Method.spelling : Method → String
  | .transcribed => "consruct"
  | .construct => "construct"

structure Program where
  parent : String
  fallback : String
  ordinaryValue : Nat
  method : Method
  report : Nat
  explicit : String
  implicit : String
  deriving Lean.ToExpr

def fresh (p : Program) : Bool :=
  !["get"].contains p.parent &&
  !["get",p.parent].contains p.fallback &&
  !["get",p.parent,p.fallback].contains p.explicit &&
  !["get",p.parent,p.fallback,p.explicit].contains p.implicit

open SmSuperDispatch (number)

def id := SmClassArrow.id

def parent (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← id (← take [.word "class"] ts)
  pure (x,← take [.lc,.word "constructor",.lp,.rp,.lc,.rc,.rc] t)

def negative (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  take [.arrow] (← tight t)

def first (parent : String) (t : Tokens) : Option (String × Nat × Method × Tokens) := do
  let (x,t) ← id (← take [.word "function"] t)
  let t ← take [.lp,.rp,.lc,.rc,.word x,.dot,.word "prototype",.eq] t
  let (n,t) ← number t
  let t ← negative (← take [.semi] t)
  let ⟨.word field,_⟩::t ← take [.word "Reflect",.dot] t | none
  let m ← match field with
    | "consruct" => some Method.transcribed
    | "construct" => some Method.construct
    | _ => none
  let t ← take [.lp,.word parent,.comma,.lb,.rb,.comma,.word x,.rp,.rp,.semi] t
  pure (x,n,m,t)

def hook (t : Tokens) : Option (Nat × Tokens) := do
  let (a,t) ← id (← take [.word "function",.word "get",.lp] t)
  let (b,t) ← id (← take [.comma] t)
  let (c,t) ← id (← take [.comma] t)
  guard (a != b && a != c && b != c)
  let (s,t) ← textToken (← take [.rp,.lc,.word "if",.lp,.word b,.same] t)
  guard (Values.Text.equal s (ascii "prototype"))
  let (n,t) ← number (← tight (← take [.rp,.word "return"] t))
  let t ← tight (← take [.semi,.word "return"] t)
  let t ← take [.word "Reflect",.dot,.word "get",.lp,.word a,.comma,.word b,
    .comma,.word c,.rp,.semi,.rc] t
  pure (n,t)

def branch (form : Form) (par : String) (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← id (← take [.word "class"] t)
  let t ← take [.word "extends",.word par,.lc] t
  let t ← match form with
    | .explicit => take [.word "constructor",.lp,.rp,.lc,.word "super",.lp,.rp,.semi,.rc] t
    | .implicit => some t
  let t ← negative (← take [.rc] t)
  let t ← take [.word "new",.word "new",.word "Proxy",.lp,.word x,.comma,
    .lc,.word "get",.rc,.rp,.lp,.rp,.rp,.semi] t
  pure (x,t)

def parse (ts : Tokens) : Option Program := do
  let (base,t) ← parent ts
  let (other,n,m,t) ← first base t
  let (reported,t) ← hook t
  let (x,t) ← branch .explicit base t
  let (y,[]) ← branch .implicit base t | none
  let p := Program.mk base other n m reported x y
  guard (fresh p)
  pure p

end JsProof.Test262.SmSuperProxy
