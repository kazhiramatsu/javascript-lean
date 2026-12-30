import Test262SmTargetCall
import ObjectArgumentsSelection

/-!
Read comparison loops, the write to the first absent index and each independent ordinary or spread construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetArgs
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

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead current function step Active Rounds)
open Assign (indexKey lengthKey)
open Arguments (visible atIndex)

abbrev lex := SmTargetCall.lex

structure Row where
  content : List Nat
  args : List Nat
  spread : Bool
  count : Nat
  deriving Lean.ToExpr

structure Program where
  name : String
  formal : String
  assigned : Nat
  rows : List Row
  deriving Lean.ToExpr

def argumentsLength := take [.word "arguments",.dot,.word "length"]

def definition (a : String) (t : Tokens) : Option (String × String × Nat × Tokens) := do
  let (x,t) ← cls (← take [.word "function"] t)
  let (formal,t) ← cls (← take [.lp] t)
  guard (a != x && a != formal)
  let t ← argumentsLength (← same (← take [.rp,.lc] t))
  let t ← finish (← take [.comma,.word a,.dot,.word "length",.rp] t)
  let (i,t) ← cls (← take [.word "for",.lp,.word "let"] t)
  guard (i != a)
  let t ← argumentsLength (← take [.eq,.number 0,.semi,.word i,SmStrictRebind.less] t)
  let t ← take [.increment,.rp] (← tight (← take [.semi,.word i] t))
  let t ← finish (← take [.word "arguments",.lb,.word i,.rb,.comma,.word a,.lb,.word i,.rb,.rp]
    (← same t))
  let (tmp,t) ← cls (← take [.word "let"] t)
  guard (tmp != a && tmp != formal)
  let t ← finish (← target (← take [.eq] t))
  let t ← argumentsLength (← take [.word "arguments",.lb] t)
  let (n,t) ← number (← take [.rb,.eq] t)
  let t ← target (← same (← finish t))
  pure (x,formal,n,← take [.rc] (← finish (← take [.comma,.word tmp,.rp] t)))

def entries (close : Lexeme) : Nat → Tokens → Option (List Nat × Tokens)
  | 0,_ => none
  | fuel+1,t => do
    if let some u := take [close] t then pure ([],u)
    else
      let (n,t) ← number t
      if let some u := take [.comma] t then
        let (xs,v) ← entries close fuel u
        pure (n::xs,v)
      else pure ([n],← take [close] t)

def row (a x : String) (t : Tokens) : Option (Row × Tokens) := do
  let (content,t) ← entries .rb 10 (← take [.word a,.eq,.lb] t)
  let (n,t) ← loopHead none [x] (← finish t)
  let t ← take [.word "new",.word x,.lp] t
  if let some u := take [SmSuperSpread.dots,.lb] t then
    let (args,u) ← entries .rb 10 u
    pure (⟨content,args,true,n⟩,← finish (← take [.rp] u))
  else
    let (args,u) ← entries .rp 10 t
    pure (⟨content,args,false,n⟩,← finish u)

def rows (a x : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,t => do
    let (r,t) ← row a x t
    pure (r::(← rows a x n t))

def parse (t : Tokens) : Option Program := do
  let (a,t) ← cls (← take [.word "var"] t)
  let (x,formal,n,t) ← definition a (← finish t)
  let rs ← rows a x 12 t
  guard (!rs.isEmpty)
  pure ⟨x,formal,n,rs⟩

end JsProof.Test262.SmTargetArgs
