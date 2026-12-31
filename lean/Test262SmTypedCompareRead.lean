import Test262SmTypedCompareGate

/-!
Recognize the two complementary comparator loops, including exact arrow and Proxy syntax, disjoint argument identities, and the final omitted argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedCompare
open Objects
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight)
open SmClassEnvironments (throws)
open SmSuperSpread (number)
open SmTypedLoop (Literal Visits Completed drain)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (target targetId callbackId firstId secondId)
open TypedArrayBrands (enter comparatorOK)
open TypedSortGate (entry)
open TypedArrays.Order (Query Allowed Access compareAll InOrder)

abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece

structure Program where
  size : Nat
  failing : List Expr
  passing : List Expr
  deriving Lean.ToExpr

def expr : Tokens → Option (Expr × Tokens)
  | ⟨.word "null",_⟩ :: t => some (.nil,t)
  | ⟨.number 0,_⟩ :: t => some (.zero,t)
  | ⟨.word "true",_⟩ :: t => some (.yes,t)
  | ⟨.word "Symbol",_⟩ :: t => do pure (.symbol,← take [.lp,.rp] t)
  | ⟨.lc,_⟩ :: t => do pure (.object,← take [.rc] t)
  | ⟨.lb,_⟩ :: t => do pure (.array,← take [.rb] t)
  | ⟨.word "undefined",_⟩ :: t => some (.undef,t)
  | ⟨.lp,_⟩ :: t => do
      let t ← tight (← take [.rp] t)
      pure (.arrow,← take [.arrow,.lc,.rc] t)
  | ⟨.word "Math",_⟩ :: t => do pure (.max,← take [.dot,.word "max"] t)
  | ⟨.word "class",_⟩ :: t => do pure (.cls,← take [.lc,.rc] t)
  | ⟨.word "new",_⟩ :: t => do pure (.proxy,← take [.word "Proxy",.lp,.word "function",
      .lp,.rp,.lc,.rc,.comma,.lc,.rc,.rp] t)
  | _ => none

def entries : Nat → Tokens → Option (List Expr × Tokens)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← expr t
    match t with
    | ⟨.comma,_⟩ :: t =>
      let (xs,t) ← entries n t
      guard (!xs.contains x)
      pure (x::xs,t)
    | ⟨.rb,_⟩ :: t => pure ([x],t)
    | _ => none

def loop (bad : Bool) (ts : Tokens) : Option (List Expr × Tokens) := do
  let name := if bad then "invalidComparator" else "validComparator"
  let t ← take [.word "for",.lp,.word "let",.word name,.word "of",.lb] ts
  let (xs,t) ← entries 11 t
  let t ← take [.rp,.lc] t
  let t ← if bad then throws "TypeError" t else some t
  let t ← take [.word "typedArray",.dot,.word "sort",.lp,.word name,.rp] t
  let t ← if bad then take [.rp] t else some t
  pure (xs,← take [.semi,.rc] t)

def parse (ts : Tokens) : Option Program := do
  let (n,t) ← number (← take [.word "const",.word "typedArray",.eq,.word "new",
    .word "Int32Array",.lp] ts)
  let (a,t) ← loop true (← take [.rp,.semi] t)
  let (b,t) ← loop false t
  guard (a.all fun x => !b.contains x)
  let [] ← take [.word "typedArray",.dot,.word "sort",.lp,.rp,.semi] t | none
  pure ⟨n,a,b⟩

end JsProof.Test262.SmTypedCompare
