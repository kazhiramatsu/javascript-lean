import JPreservationBridgeCountdownHistory

/-!
Projection at any assertion index. Strict calls consume exactly one
fresh environment each. The value of any shared counter used by the
script can still be read, through GetValue, after the final call.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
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
open Local (Parsed FreshEval strictRoot inEval)
open Comparison.Mutable (request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base start : St} {src : E .t_string} {file : Prog} {out : Out} {p : Program}
  {item : Objects.Value} {n : Nat} {hit : Bool}

variable {w t : World} {obs : Observation}

variable {tests : List Assertion} {events : List Observation} {last : St}

theorem History.strict_count (h : History cfg true base w tests events t last)
    (enter : FreshEval base (Global.entry true) n) :
    FreshEval last (Global.entry true) (n + tests.length) := by
  induction h generalizing n with
  | done => exact enter
  | more pair _ ih =>
    have stored := pair.writes
    rw [fresh] at stored
    cases stored with
    | @isolated i current next =>
      have same : n = i := by
        have key := enter.alloc.counter.symm.trans current.alloc.counter
        exact Int.ofNat_inj.mp (T.z.inj key)
      subst i
      rw [List.length_cons,Nat.add_comm _ 1,← Nat.add_assoc]
      exact ih next

theorem History.retains {word : Values.Text}
    (h : History cfg false base w tests events t last)
    (seen : Current base word (.primitive (.number .posZero))) :
    Current last word (.primitive (.number .posZero)) := by
  induction h with
  | done => exact seen
  | @more base _ _ _ _ p _ _ post _ _ _ _ _ pair _ ih =>
    apply ih
    cases pair.writes with
    | shared _ frame updated =>
      by_cases same : word = p.word
      · rw [same]; exact updated
      · have ne : Objects.Key.string word ≠ .string p.word :=
          fun eq => same (Objects.Key.string.inj eq)
        exact ⟨updated.table,seen.name,(frame.others _ ne).trans seen.found⟩

def Each (cfg : Input) (strict : Bool) (base : St) (tests : List Assertion)
    (events : List Observation) (last : St) : Prop :=
  ∀ (i : Nat) a, tests[i]? = some a →
    ∃ (before : St) (w : World) (obs : Observation) (t : World) (p : Program)
      (src : E .t_string) (file : Prog) (post : St) (out : Out),
      events[i]? = some obs ∧ Later base.val before.val ∧
      Pairing cfg strict before w a obs t p src file post out ∧
      (strict = false → Local.Evaluation cfg last caller (Local.identifier p.key) last (num .posZero))

theorem History.each (h : History cfg strict base w tests events t last) :
    Each cfg strict base tests events last := by
  induction h with
  | done =>
    intro i a read
    cases i <;> cases read
  | @more base w next a obs p src file post last out tests events t pair tail ih =>
    intro i row read
    cases i with
    | zero =>
      cases read
      refine ⟨base,w,obs,next,p,src,file,post,out,rfl,.refl _,pair,?_⟩
      intro shared
      subst strict
      cases pair.writes with
      | shared _ _ zero => exact (tail.retains zero).read (.primitive (.number .posZero))
    | succ i =>
      obtain ⟨s,v,o,u,q,b,f,n,r,observed,later,compared,final⟩ := ih i row read
      exact ⟨s,v,o,u,q,b,f,n,r,observed,pair.later.trans later,compared,final⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Countdown
