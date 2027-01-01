import JPreservationBridgeTriedHistory

/-!
Projection at any assertion index. Count both kinds of environment allocation.
A strict call creates an additional environment. The value of any shared counter used by the
script can still be read, through GetValue, after the final call.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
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

def added (strict : Bool) (a : Assertion) :=
  match select strict a with
  | none => 0
  | some p => (if strict then 1 else 0) + p.route.count

theorem History.allocated (h : History cfg strict base w tests events t last)
    (enter : Allocation base.val n) :
    Allocation last.val (n + (tests.map (added strict)).sum) := by
  induction h generalizing n with
  | done => exact enter
  | more pair _ ih =>
    rw [List.map_cons,List.sum_cons,added,pair.selected,← Nat.add_assoc]
    apply ih
    have stored := pair.writes
    generalize presentAt _ _ _ = h at stored
    cases stored with
    | @isolated i current next =>
      have same : n = i := Int.ofNat_inj.mp (T.z.inj (enter.counter.symm.trans current.alloc.counter))
      subst i
      rw [← Nat.add_assoc]
      exact next.alloc
    | shared _ frame =>
      simp only [Bool.false_eq_true,ite_false,Nat.zero_add]
      exact frame.allocation _ enter

theorem History.retains {word : Values.Text} {i : Nat}
    (h : History cfg false base w tests events t last)
    (seen : Current base word (.primitive (.number (.ofNat i)))) (old : i = 1 ∨ i = 2) :
    ∃ j, (j = 1 ∨ j = 2) ∧ Current last word (.primitive (.number (.ofNat j))) := by
  induction h generalizing i with
  | done => exact ⟨i,old,seen⟩
  | @more base _ _ _ _ p _ _ post _ _ _ _ _ pair _ ih =>
    cases pair.writes with
    | shared _ frame updated =>
      by_cases same : word = p.word
      · apply ih (i := Numeric.finalNat p.again)
        · rw [same]; exact updated
        · cases p.again <;> decide
      · have ne : Objects.Key.string word ≠ .string p.word :=
          fun eq => same (Objects.Key.string.inj eq)
        exact ih ⟨updated.table,seen.name,(frame.other _ ne).trans seen.found⟩ old

def Each (cfg : Input) (strict : Bool) (base : St) (tests : List Assertion)
    (events : List Observation) (last : St) : Prop :=
  ∀ (i : Nat) a, tests[i]? = some a →
    ∃ (before : St) (w : World) (obs : Observation) (t : World) (p : Program)
      (src : E .t_string) (file : Prog) (post : St) (out : Out),
      events[i]? = some obs ∧ Later base.val before.val ∧
      Pairing cfg strict before w a obs t p src file post out ∧
      (strict = false → ∃ j, (j = 1 ∨ j = 2) ∧
        Local.Evaluation cfg last caller (Local.identifier p.key) last (num (.ofNat j)))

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
      | shared _ _ stored =>
        have n : Numeric.finalNat p.again = 1 ∨ Numeric.finalNat p.again = 2 := by
          cases p.again <;> decide
        obtain ⟨j,allowed,found⟩ := tail.retains stored n
        exact ⟨j,allowed,found.read (.primitive (.number (.ofNat j)))⟩
    | succ i =>
      obtain ⟨s,v,o,u,q,b,f,n,r,observed,later,compared,final⟩ := ih i row read
      exact ⟨s,v,o,u,q,b,f,n,r,observed,pair.later.trans later,compared,final⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
