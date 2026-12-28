import Test262AnnexClosureBlockRead

/-!
Require the exact call sites and the full body obtained by joining all eval argument literals. The snapshots have distinct names and the last alias is chosen by the actual caller grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexClosure
open JsProof.Test262.Runtime (Tokens Lexeme)
open Values (Text)
open AnnexEval (Route Literal globalCall)
open AsyncFromSync (take)
open AnnexBinding (claim)
open GeneratorMeta (unpack)
open AnnexConflict (textArgument wrapper)

structure Caller where
  route : Route
  chunks : List Text
  firstResult : Literal
  finalCell : Literal
  aliasResult : Literal

def source (ts : Tokens) : Option Caller := do
  let t ← take [.word "var",.word "initialBV",.comma,.word "currentBV"] ts
  let (route,chunks,dest,t) ← match t with
    | ⟨.comma,_⟩::u => do
      let (chunks,t) ← wrapper (← take [.word "varBinding",.semi] u)
      pure (Route.procedure,chunks,"varBinding",t)
    | _ => do
      let ((route,chunks),t) ← globalCall (← take [.semi] t)
      let t ← take [.word "f",.lp,.rp,.semi] t
      pure (route,chunks,"f",t)
  let (a,t) ← claim [.word "initialBV",.lp,.rp] t
  let (b,t) ← claim [.word "currentBV"] t
  let (c,[]) ← claim [.word dest,.lp,.rp] t | none
  pure ⟨route,chunks,a,b,c⟩

def Caller.program (c : Caller) (b : Code) : Program :=
  ⟨⟨c.route,b⟩,c.firstResult,c.finalCell,c.aliasResult⟩

def parse (ts : Tokens) : Option Program := do
  let caller ← source ts
  let b ← textArgument (bodyRead caller.route) caller.chunks
  pure (caller.program b)

def Linked (ts : Tokens) (q : Program) :=
  ∃ c b, source ts = some c ∧ AnnexConflict.Decoded (bodyRead c.route) c.chunks b ∧
    q = c.program b

theorem linked {ts p} (ok : parse ts = some p) : Linked ts p := by
  obtain ⟨_,a,ok⟩ := unpack ok
  obtain ⟨_,b,eq⟩ := unpack ok
  exact ⟨_,_,a,AnnexConflict.text_sound b,(Option.some.inj eq).symm⟩

end JsProof.Test262.AnnexClosure
