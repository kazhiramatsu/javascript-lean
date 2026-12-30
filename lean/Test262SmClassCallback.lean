import Test262SmClassCallbackSort
import Test262Reflexivity

/-!
A source-linked diagnostic, conditional on at least one comparison. The empty trace has no such guarantee.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassCallback
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)
open SmClassDirect (blocked classOps Continuation)
open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open ArraySort.Abort (Allowed trace)
open TypedArrays.Order (Query)

-- We quantify over a supplied trace of comparisons. For an empty
-- query trace the sort gate returns normally and the second assertion
-- lacks its required throw. We make no reachability claim about that
-- trace for a particular implementation.
def passes (qs : List Query) : Bool :=
  match (trace 1 qs).completion with
  | .normal => false
  | .testError => true

theorem pass_iff {p : Program} {qs} (ok : Allowed p.items qs) :
    passes qs = true ↔ qs ≠ [] := by
  rw [← nonempty_iff p qs ok]
  unfold passes
  cases (trace 1 qs).completion with
  | normal => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
  | testError => exact ⟨fun _ => rfl,fun _ => rfl⟩

def sample (p : Program) : Query := (num p.second,num p.first)

theorem admitted (p : Program) : Allowed p.items [sample p] := by
  intro q mem
  cases mem with
  | head => exact ⟨.tail _ (.head _),.head _⟩
  | tail => contradiction

structure Runs (p : Program) : Prop where
  first : Replaced p
  source : Collected p
  gate : ∀ qs, Allowed p.items qs → (passes qs = true ↔ qs ≠ [])
  positive : ∀ q qs, Allowed p.items (q::qs) → Stopped p q qs ∧
    ∃ t, SmClassReject.Caught 2 HarnessSelf.initial t ∧
      t.nodes.length = HarnessSelf.initial.nodes.length + 2
  exampleQuery : Allowed p.items [sample p] ∧ passes [sample p] = true
  contrast : Allowed p.items [] ∧ passes [] = false ∧
    ∃ t, SmClassReject.Caught 1 HarnessSelf.initial t ∧
      t.nodes.length = HarnessSelf.initial.nodes.length + 1

def approved (p : Program) : Bool := passes [sample p] && !passes []

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  constructor
  · intro _
    refine ⟨replaced p,collected p,fun _ => pass_iff,?_,⟨admitted p,rfl⟩,?_⟩
    · intro q qs ok
      obtain ⟨t,both⟩ := SmClassReject.checked 2 SmIntrinsicError.initial
      exact ⟨stopped ok,t,both,both.post.1⟩
    · obtain ⟨t,one⟩ := SmClassReject.checked 1 SmIntrinsicError.initial
      exact ⟨(fun _ m => nomatch m),rfl,t,one,one.post.1⟩
  · intro _
    rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmClassCallback
