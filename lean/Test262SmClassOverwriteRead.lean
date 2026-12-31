import Test262SmClassOverwriteSyntax

/-!
The first block uses six declarations, the second uses six expressions with the same lexical spellings in a fresh scope. Both blocks share the global result var. Require all sixteen actual comparisons and each receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassOverwrite
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


def check (t : Tokens) : Option (Nat × Tokens) := do
  let (n,u) ← number (← take [.word "result",.comma] (← same t))
  pure (n,← endCheck u)

def action (expr : Bool) (x : String) (instanceName : Option String) (t : Tokens) :
    Option (Action × Tokens) := do
  let start := if expr then [Lexeme.word "let",.word x,.eq,.word "class"] else [.word "class",.word x]
  let (shape,u) ← elements 10 none (← take [.lc] (← take start t))
  let u ← if expr then finish u else pure u
  let (pre,call,u) ← match instanceName with
    | some v => do
      let u ← finish (← take [.word "var",.word v,.eq,.word "new",.word x,.lp,.rp] u)
      let (n,u) ← check u
      let u ← finish (← take [.word v,.dot,.word "constructor",.lp,.rp] u)
      pure (some n,true,u)
    | none => do
      let u ← take [.word "new",.word x,.lp,.rp,.dot,.word "method"] u
      if let some v := take [.lp,.rp] u then pure (none,true,← finish v)
      else pure (none,false,← finish u)
  let (n,u) ← check u
  pure (⟨x,shape,pre,call,n⟩,u)

def row : List (String × Option String) :=
  [("a",some "aInst"),("b",some "bInst"),("c",none),("d",none),("e",none),("f",none)]

def items (expr : Bool) : List (String × Option String) → Tokens → Option (List Action × Tokens)
  | [],t => some ([],t)
  | (x,v)::xs,t => do
    let (step,u) ← action expr x v t
    let (rest,u) ← items expr xs u
    pure (step::rest,u)

def block (expr : Bool) (t : Tokens) : Option (Block × Tokens) := do
  let (n,u) ← number (← take [.lc,.word "var",.word "result",.eq] t)
  let (qs,u) ← items expr row (← finish u)
  pure (⟨n,qs⟩,← take [.rc] u)

def parse (t : Tokens) : Option Program := do
  let (a,u) ← block false t
  let (b,[]) ← block true u | none
  pure ⟨a,b⟩

end JsProof.Test262.SmClassOverwrite
