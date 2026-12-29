import Test262AtomicAgentParent

/-!
Consume both Scripts to the end. Each success retains the whole chain from the outer declarations through cooked template expansion to the checked worker body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

def readProgram : Read Program := fun ts => do
  let ((env,prior),ts) ← setup ts
  let (text,ts) ← expand env (ts.length+1) true ts
  let (view,ts) ← afterStart prior ts
  let body ← child false view text
  continuation env view body ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

def Spawned (tokens : Tokens) (p : Program) (text : Text) :=
  ∃ env prior beginAt endAt rest ts, setup tokens = some ((env,prior),beginAt) ∧
    Expanded env true beginAt text endAt ∧ afterStart prior endAt = some (p.view,rest) ∧
    (∀ u ∈ text, u < 128) ∧
    Numeral.Scanner.Stream.Scanned part false (text.map Char.ofNat) ts ∧
    receive false p.view ts = some (p.code,[]) ∧
    continuation env p.view p.code rest = some (p,[])

theorem generated (ok : parse tokens = some p) : ∃ text, Spawned tokens p text := by
  obtain ⟨⟨⟨env,prior⟩,a⟩,outer,more⟩ := unpack (consumed ok)
  obtain ⟨⟨text,b⟩,build,more⟩ := unpack more
  obtain ⟨⟨view,c⟩,next,more⟩ := unpack more
  obtain ⟨body,inner,done⟩ := unpack more
  obtain ⟨rfl,rfl⟩ := linked done
  obtain ⟨safe,ts,scan,childBody⟩ := child_read inner
  exact ⟨text,env,prior,a,b,c,ts,outer,expanded build,next,safe,scan,childBody,done⟩

end JsProof.Test262.AtomicAgent
