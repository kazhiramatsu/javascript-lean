import Test262FunctionApplyVectorsCoerce

/-! A successful function call records a measurement with its complete conversion and a prefix of exactly that many indexed reads. The invocation cannot skip a read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)

def batch (q : Hooks) := applied (convertedOps q) 32 done (start q) selfId

def accepts (q : Hooks) : Bool :=
  match batch q with
  | some (.normal (.primitive .undef),t) => same t.extra.answer q.expected
  | _ => false

def Converted (q : Hooks) :=
  ∃ (xs : List V), ∃ v s n t u, Conversion.Exotic.Converts (boxMethod q) 1 (start q)
      (some .number) inputId (.normal v,s) ∧
    numeric s v = some (.normal n,s) ∧ xs.length = ArraySearch.toLength n ∧
    PrefixReads (convertedOps q) 4 s 0 xs.length xs t ∧
    done t 10 selfId xs = some (.normal .undef,u) ∧
    same u.extra.answer q.expected = true

theorem converted {q} (ok : accepts q = true) : Converted q := by
  unfold accepts at ok
  split at ok
  next u success =>
    obtain ⟨xs,t,⟨n,s,⟨x,w,m,read,step,len⟩,_,tail⟩,finish⟩ := returned.mp success
    rw [length_input] at read
    cases read
    obtain ⟨v,called,num⟩ := conversion step
    refine ⟨xs,v,s,m,t,u,called,num,tail.length.trans len.symm,?_,finish,ok⟩
    rw [tail.length]
    exact tail
  next => cases ok

end JsProof.Test262.FunctionApplyVectors
