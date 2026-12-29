import Test262AsyncAtomicAgentFinish
import Test262AsyncAtomicAgentCounter

/-!
Connect report delivery to the native promise chain and prove the callback runs once with the actual result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished Body Summary Executed)
open Async (Outcome)

open AtomicAgent (initial CorrectNotice Notice validNotice)

structure Program where
  view : View
  code : Body
  first : Text
  second : Text
  post : Notice
  deriving Lean.ToExpr, Repr

def Program.checks (p : Program) := [p.first,p.second]

def run (_strict : Bool) (p : Program) : Option Summary := do
  let out ← AtomicAgent.worker true p.view p.code
  guard (decide (out.messages = p.checks ∧ p.first ≠ [] ∧ p.second ≠ []))
  guard (validNotice (some p.post))
  pure out

structure Runs (_strict : Bool) (p : Program) (out : Summary) : Prop where
  executed : Executed true p.view p.code out
  same : out.messages = p.checks
  first : p.first ≠ []
  second : p.second ≠ []
  notify : CorrectNotice (some p.post)

theorem run_iff : run strict p = some out ↔ Runs strict p out := by
  constructor
  · intro ok
    obtain ⟨_,code,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    obtain ⟨_,notice,ok⟩ := unpack ok
    cases ok
    obtain ⟨same,x,y⟩ := of_decide_eq_true (GeneratorMeta.guarded same)
    exact ⟨AtomicAgent.worker_iff.mp code,same,x,y,
      AtomicAgent.notice_iff.mp (GeneratorMeta.guarded notice)⟩
  · intro ok
    rw [run,AtomicAgent.worker_iff.mpr ok.executed]
    dsimp only [Bind.bind,Option.bind]
    rw [AtomicAgent.notice_iff.mpr ok.notify,decide_eq_true
      (show out.messages = p.checks ∧ p.first ≠ [] ∧ p.second ≠ [] from
       ⟨ok.same,ok.first,ok.second⟩)]
    rfl

/-- The successful call on a stored value has its ordinary object result
read before publication. This branch has no waiting record and no job. -/
theorem Runs.immediate (ok : Runs strict p out) (stored : p.code = .store)
    (h : AtomicImmediate.World S) (proto : Objects.ObjectId)
    (ops : Objects.Calls (AtomicImmediate.External S)) :
    let (id,k) := AtomicImmediate.publish h proto .mismatch
    Objects.get ops k id AtomicImmediate.asyncKey (.object id) 1 =
        some (.normal (.primitive (.flag false)),k) ∧
    Objects.get ops k id AtomicImmediate.valueKey (.object id) 1 =
        some (.normal (.primitive (.text p.second)),k) ∧
    k.extra.waiters = h.extra.waiters ∧ k.extra.jobs = h.extra.jobs := by
  have called := ok.executed
  rw [stored] at called
  have same := ok.same
  cases called
  have label := (List.cons.inj (List.cons.inj same).2).1
  dsimp only
  rw [← label]
  have result := AtomicImmediate.reads h proto .mismatch ops
  exact ⟨result.1,result.2,rfl,rfl⟩

/-- getReportAsync retries a falsy message. A matched nonempty string
is essential even after the producer and consumer have both finished. -/
theorem Runs.truthy (ok : Runs strict p out) (x : Text) (mem : x ∈ out.messages) :
    (Datum.text x).truth = true := by
  rw [ok.same] at mem
  have used : x ≠ [] := by
    cases mem with
    | head => exact ok.first
    | tail _ more =>
      cases more with
      | head => exact ok.second
      | tail _ none => cases none
  cases x with
  | nil => exact False.elim (used rfl)
  | cons => rfl

/-- Private unsuccessful checks only determine whether a given report
was already available on its first poll. -/
def availability (ready : Bool) : List Event → List Bool
  | [] => []
  | .poll::tail => availability false tail
  | .read _::tail => ready :: availability true tail
  | _::tail => availability ready tail

theorem arrival_length (walk : Steps s es t) (ready : Bool) :
    s.received.length + (availability ready es).length = t.received.length := by
  induction walk generalizing ready with
  | done => rfl
  | cons head _ ih =>
    cases head with
    | take =>
      have more := ih true
      dsimp only at more
      rw [List.length_append,List.length_cons,List.length_nil] at more
      rw [availability,List.length_cons,← more,Nat.add_assoc,Nat.add_comm 1]
    | miss => exact ih false
    | announce | spin | send | see | leave => exact ih ready

theorem Runs.delivery (ok : Runs strict p out)
    (walk : Steps (initial out.messages) trace last) (done : Finished last) :
    ∃ first second, availability true trace = [first,second] := by
  have n := arrival_length walk true
  rw [AtomicAgent.received_all walk done,ok.same] at n
  change 0 + _ = 2 at n
  rw [Nat.zero_add] at n
  generalize availability true trace = xs at *
  cases xs with
  | nil => cases n
  | cons x xs =>
    cases xs with
    | nil => cases n
    | cons y ys =>
      cases ys with
      | nil => exact ⟨_,_,rfl⟩
      | cons => cases n

structure Completed (v : View) (x y : Text) (first second : Bool) (r : Outcome)
    (out : Result) : Prop where
  route : ∃ s t, Started v s ∧ Pair s x y second first t ∧ FinishedJobs t r out

theorem completed (v : View) (x y : Text) (first second : Bool)
    (r : Outcome) (allowed : r.supported = true) :
    ∃ out, Completed v x y first second r out ∧ out.calls = [r] ∧
      out.ledger.queue = [] ∧ out.ledger.unhandled = [] := by
  obtain ⟨s,start⟩ := started v
  obtain ⟨t,path,ok,idle⟩ := paired start x y first second
  obtain ⟨out,last⟩ := forwarded ok idle r allowed
  exact ⟨out,⟨s,t,start,path,last⟩,last.calls,last.empty,last.clean⟩

theorem Completed.once (ok : Completed v x y first second r out) :
    out.calls = [r] ∧ out.ledger.lookup 1 = some (.settled r) ∧
    out.ledger.lookup 2 = some (.settled unit) ∧ out.ledger.queue = [] ∧
    out.ledger.unhandled = [] := by
  obtain ⟨_,_,_,_,last⟩ := ok.route
  exact ⟨last.calls,last.first,last.second,last.empty,last.clean⟩

end JsProof.Test262.AsyncAtomicAgent
