import JPreservationBridgeMutableChain

/-!
Each comparison comes from the corresponding step in the same run.
The cell allocated at that index can still be inspected in the final
state. A repeated spelling of the variable never overwrites it.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

open Total.Heap
open Local (Parsed FreshEval strictRoot inEval singleArg callEval configure)
variable {base : St} {caller : Ctx} {n : Nat} {src : E .t_string} {file : Prog}
  {out : Out} {p : Counter}

variable {w t : World} {obs : Observation} {root : FreshEval base caller n}
  {tests : List Assertion} {events : List Observation} {last : St}

def Each (cfg : Input) (caller : Ctx) (n : Nat)
    (tests : List Assertion) (events : List Observation) (last : St) : Prop :=
  ∀ (i : Nat) (a : Assertion), tests[i]? = some a →
    ∃ (before : St) (root : FreshEval before caller (n+i))
      (w : World) (obs : Observation) (t : World) (p : Counter)
      (src : E .t_string) (file : Prog) (post : St) (out : Out),
      events[i]? = some obs ∧ Pairing cfg root w a obs t p src file post out ∧
      Local.Cell last.val (index (n+i)) (p.lastTable before.val (n+i)) p.key true (flag false)

theorem History.each (h : History cfg caller root w tests events t last) :
    Each cfg caller n tests events last := by
  induction h with
  | done =>
    intro i a read
    cases i <;> cases read
  | @more base n root w next a obs p src file post last out tests events t pair tail ih =>
    intro i row read
    cases i with
    | zero =>
      cases read
      obtain ⟨_,_,work⟩ := pair.legacy.work
      have frame := tail.frame
      have prior := work.final
      have env := frame.2.2.2 _ prior.live
      have cell : Local.Cell last.val (index n) (p.lastTable base.val n) p.key true (flag false) :=
        ⟨⟨frame.2.1.state,env.trans prior.hit⟩,prior.value_at⟩
      exact ⟨base,root,w,obs,next,p,src,file,post,out,rfl,pair,cell⟩
    | succ i =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih i row read

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
