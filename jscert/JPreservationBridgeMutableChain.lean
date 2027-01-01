import JPreservationBridgeMutablePair

/-!
A sequence of successful comparisons threads the actual ES5 post-
state into the next direct eval. No per-assertion state reset or change
of parser configuration is allowed in this relation.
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

inductive History (cfg : Input) (caller : Ctx) :
    {base : St} → {n : Nat} → FreshEval base caller n →
      World → List Assertion → List Observation → World → St → Prop where
  | done {base : St} {n : Nat} {root : FreshEval base caller n} {w : World} :
      History cfg caller root w [] [] w base
  | more {base : St} {n : Nat} {root : FreshEval base caller n} {w next : World} {a : Assertion} {obs : Observation} {p : Counter}
      {src : E .t_string} {file : Prog} {post last : St} {out : Out}
      {tests : List Assertion} {events : List Observation} {t : World}
      (pair : Pairing cfg root w a obs next p src file post out)
      (rest : History cfg caller pair.legacy.restart next tests events t last) :
      History cfg caller root w (a :: tests) (obs :: events) t last

theorem history (bridge : Projects (Execution.Derives cfg))
    (root : FreshEval base caller n) (mode : caller.val.atN 3 = flag true)
    (run : Completions.Sequence (driver false) true w tests events t)
    (ready : ListedInputs cfg tests) (full : covered true tests = true) :
    ∃ last, History cfg caller root w tests events t last := by
  induction run generalizing base n with
  | done => exact ⟨_,.done⟩
  | @more w a obs u tests events t step rest ih =>
    rw [covered,List.all_cons,Bool.and_eq_true] at full
    have active := full.1
    rw [allAgreement] at active
    cases hit : select true a with
    | none => rw [hit] at active; cases active
    | some p =>
      obtain ⟨_,_,post,_,pair⟩ := step_pair bridge root mode step hit (ready (.head _) hit)
      obtain ⟨last,tail⟩ := ih pair.legacy.restart
        (fun mem ok => ready (.tail _ mem) ok) full.2
      exact ⟨last,.more pair tail⟩

theorem History.frame (h : History cfg caller root w tests events t last) :
    t.globals = w.globals ∧ FreshEval last caller (n + tests.length) ∧
    last.val.atN 0 = base.val.atN 0 ∧
    ∀ q, Bound (base.val.atN 1) q →
      getKey (last.val.atN 1) q = getKey (base.val.atN 1) q := by
  induction h with
  | done => exact ⟨rfl,by rw [List.length_nil,Nat.add_zero]; assumption,rfl,fun _ _ => rfl⟩
  | more pair _ ih =>
    obtain ⟨_,_,work⟩ := pair.legacy.work
    obtain ⟨external,allocated,objects,env⟩ := ih
    refine ⟨external.trans pair.modern.outside,?_,objects.trans work.frame.1,?_⟩
    · rw [List.length_cons,Nat.add_succ,← Nat.succ_add]
      exact allocated
    · intro q bound
      exact (env q (work.later.environment q bound)).trans (work.frame.2.1 q bound)

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Mutable
