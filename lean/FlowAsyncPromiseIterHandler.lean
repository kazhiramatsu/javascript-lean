import FlowAsyncPromiseIterActions

/-! Execute only the selected listener, with short-circuiting on a
    false assertion. A host complaint and a thrown assertion have
    different dependent outcomes and different notification logs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseIterComposition
open Values
open AsyncPromiseIter (Subject Event File Failure Attempt Work Ledger Batch Phase)
open Flow (Runs)

open AsyncPromiseIter (Listener Verdict assertionFailure undef)
variable {m : System} {s t : World} {v : Verdict}

def verify (r : Async.Outcome) : List AsyncPromiseIter.Test → Code Verdict
  | [] => .done .verified
  | x::xs => .read fun w =>
    demand (x.inspect w.effects w.batch.received r) fun ok =>
      if ok then verify r xs else .done .assertion

def listenTo (r : Async.Outcome) : Listener → Code Verdict
  | .failHost => .done .complaint
  | .verify test more => verify r (test::more)

theorem verify_iff (r : Async.Outcome) (tests : List AsyncPromiseIter.Test) :
    Runs m (verify r tests) s v t ↔
      AsyncPromiseIter.verify s.effects s.batch.received r tests = some v ∧ s = t := by
  induction tests with
  | nil => rw [verify,AsyncPromiseIter.verify,Runs.done_iff,Option.some.injEq]
  | cons x xs ih =>
    rw [verify,AsyncPromiseIter.verify,Runs.read_iff,demand_iff]
    cases x.inspect s.effects s.batch.received r with
    | none =>
      constructor
      · rintro ⟨_,bad,_⟩; cases bad
      · rintro ⟨bad,_⟩; cases bad
    | some ok =>
      have eq : Runs m (if ok then verify r xs else .done .assertion) s v t ↔
          (if ok then AsyncPromiseIter.verify s.effects s.batch.received r xs else
            some .assertion) = some v ∧ s = t := by
        cases ok
        · rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,
            Runs.done_iff,Option.some.injEq]
        · exact ih
      constructor
      · rintro ⟨_,same,rest⟩
        cases same
        exact eq.mp rest
      · exact fun h => ⟨ok,rfl,eq.mpr h⟩

theorem listener_iff (r : Async.Outcome) (l : Listener) :
    Runs m (listenTo r l) s v t ↔
      l.evaluate s.effects s.batch.received r = some v ∧ s = t := by
  cases l with
  | failHost => rw [listenTo,Listener.evaluate,Runs.done_iff,Option.some.injEq]
  | verify => exact verify_iff _ _

def inspect (f : File) (r : Async.Outcome) : Code Unit :=
  .read fun w =>
    guardStep (w.batch.inspected.isNone && w.batch.verdict.isNone) <|
      (listenTo r (f.callback r)).bind fun v =>
        record (fun p => p.settle 1 v.result) <|
          .read fun u =>
            .write {u with batch := {u.batch with
              inspected := some r, verdict := some v, notices := u.batch.notices ++ v.signals}}
                (.done ())

private theorem then_eq {A B : Type} {o : Option A} {k : A → Option B} {a : A} {b : B}
    (eq : o = some a) (done : k a = some b) : (o >>= k) = some b := by
  rw [eq]; exact done

theorem inspect_exact (f : File) (r : Async.Outcome) :
    Action m (inspect f r) s (s.batch.check f s.effects r) := by
  rw [Batch.check]
  apply Action.read
  apply Action.guard
  intro t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,u,checked,rest⟩
    obtain ⟨got,rfl⟩ := (listener_iff _ _).mp checked
    rw [record,Runs.read_iff,demand_iff] at rest
    obtain ⟨p,settled,tail⟩ := rest
    cases Runs.write_iff.mp (Runs.read_iff.mp (Runs.write_iff.mp tail))
    exact ⟨_,then_eq got (then_eq settled rfl),rfl⟩
  · rintro ⟨b,ok,rfl⟩
    obtain ⟨v,got,rest⟩ := AsyncPromiseIter.bindSome ok
    obtain ⟨p,settled,rest⟩ := AsyncPromiseIter.bindSome rest
    cases rest
    exact ⟨v,s,(listener_iff _ _).mpr ⟨got,rfl⟩,
      .read (demand_iff.mpr ⟨_,settled,.write (.read (.write .done))⟩)⟩

def report (r : Async.Outcome) : Code Unit :=
  guardStep (r == undef || r == assertionFailure) <|
    record (fun p => p.settle 2 undef) <|
      .read fun u =>
        .write {u with batch := {u.batch with notices := u.batch.notices ++ [r == undef]}}
          (.done ())

theorem report_exact (r : Async.Outcome) :
    Action m (report r) s (s.batch.finish r) := by
  rw [Batch.finish]
  apply Action.guard
  apply Action.record
  exact fun _ => Action.read (Action.stop _)

def handler (f : File) : Turn → Code Unit
  | (.element i n sink,.fulfilled (.scalar (.text x))) => put f.op i n sink x
  | (.inspect,r) => inspect f r
  | (.report,r) => report r
  | _ => .blocked "unexpected item payload"

theorem handler_exact (f : File) (job : Turn) :
    Action m (handler f job) s (AsyncPromiseIter.perform f s.effects s.batch job.1 job.2) := by
  obtain ⟨task,r⟩ := job
  cases task with
  | inspect => exact inspect_exact _ _
  | report => exact report_exact _
  | element =>
    cases r with
    | rejected => exact Action.blocked
    | fulfilled value =>
      cases value <;> try exact Action.blocked
      rename_i d
      cases d <;> first | exact Action.blocked | exact put_exact _ _ _ _ _

end JsProof.Test262.AsyncPromiseIterComposition
