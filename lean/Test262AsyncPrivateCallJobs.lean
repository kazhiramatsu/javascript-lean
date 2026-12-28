import Test262AsyncPrivateCallIssue

/-!
One FIFO for constructor calls, the outside call and the returned promise. Await completes the sole generator request with a fresh iterator result. The return of an ordinary async function is already fulfilled before the caller subscribes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPrivateCall
open Values (Text Datum Number)
open Classes.DecimalKeys (splitBind)
open Classes.Elements (lineEnd block)
open Objects (Key ObjectId)
open Classes (Address Store findSlot lookup install)
open Classes.PrivateGenerator (Table dispatch)

inductive Stage where
  | unwrap (who : Role)
  | compare (who : Role)
  | outside | assimilate | forward | report
  deriving Repr, DecidableEq, Lean.ToExpr

def Task.stage : Task → Stage
  | .unwrap r _ => .unwrap r
  | .compare r .. => .compare r
  | .outside _ => .outside
  | .assimilate _ => .assimilate
  | .forward .. => .forward
  | .report _ => .report

def sequence : Form → List Stage
  | .field | .arrow => [.compare .field,.report]
  | .method => [.compare .first,.compare .second,.outside,.compare .outside,
      .assimilate,.forward,.report]
  | .generator => [.unwrap .first,.unwrap .second,.compare .first,.compare .second,
      .outside,.unwrap .outside,.assimilate,.compare .outside,.forward,.report]

structure Iteration where
  value : Datum
  done : Bool

structure Queue where
  ledger : Ledger
  results : List (Nat × Iteration) := []
  reported : Bool := false

def extract (gen : Bool) (q : Queue) (request : Nat) : Async.Outcome → Option Datum
  | .fulfilled (.scalar d) => if gen then none else some d
  | .fulfilled (.object id) => do
    guard (gen && request == id)
    let ⟨v,true⟩ ← Classes.lookup id q.results | none
    pure v
  | _ => none

def Program.wants (p : Program) : Role → Datum
  | .outside => p.returned
  | _ => p.expected

/-- Only an already registered fresh pending response can be completed.
This is stricter than the general repeated-settlement rule and catches a
duplicate generator result in an attempted replay. -/
def complete (s : Ledger) (id : Nat) (v : Async.Outcome) : Option Ledger := do
  let .pending _ ← s.lookup id | none
  s.settle id v

def runOutside (p : Program) (ctx : Context) (q : Queue) (target : Nat) :
    Option Queue := do
  let f ← readRef ctx.world ctx.c
  guard (ctx.fn = f)
  let (inner,s) ← issue p .outside q.ledger
  guard (inner ≠ target)
  -- An argument to NewPromiseResolveThenableJob, not a fulfilled promise.
  let offer : Async.Job Task := (.assimilate target,.fulfilled (.promise inner))
  pure {q with ledger := {s with queue := s.queue ++ [offer]}}

def execute (p : Program) (ctx : Context) (q : Queue) (task : Task)
    (r : Async.Outcome) : Option Queue := do
  let s := q.ledger
  match task with
  | .unwrap _ req =>
    let .fulfilled (.scalar x) := r | none
    guard (p.form.generatorBody && (Classes.lookup req q.results).isNone)
    let next ← complete s req (.fulfilled (.object req))
    pure {q with ledger := next,results := (req,⟨x,true⟩)::q.results}
  | .compare who req result =>
    let d ← extract p.form.generatorBody q req r
    guard (Harness.same d (p.wants who))
    pure {q with ledger := ← complete s result undef}
  | .outside result =>
    let .fulfilled (.scalar .undef) := r | none
    runOutside p ctx q result
  | .assimilate result =>
    let .fulfilled (.promise inner) := r | none
    guard (inner ≠ result)
    let next ← s.alloc.subscribe inner (.forward result s.fresh)
    pure {q with ledger := next}
  | .forward result ignored =>
    let .fulfilled (.scalar .undef) := r | none
    let t ← complete s result r
    pure {q with ledger := ← complete t ignored undef}
  | .report result =>
    let .fulfilled (.scalar .undef) := r | none
    guard (!q.reported)
    pure {q with ledger := ← complete s result undef,reported := true}

def pop (q : Queue) (tail : List (Async.Job Task)) :=
  {q with ledger := {q.ledger with queue := tail}}

def step (p : Program) (ctx : Context) (q : Queue) (label : Stage) : Option Queue := do
  let (task,r)::rest := q.ledger.queue | none
  guard (task.stage = label)
  execute p ctx (pop q rest) task r

theorem step_iff {p ctx q label next} : step p ctx q label = some next ↔
    ∃ task r rest, q.ledger.queue = (task,r)::rest ∧ task.stage = label ∧
      execute p ctx (pop q rest) task r = some next := by
  constructor
  · intro ok
    unfold step at ok
    cases eq : q.ledger.queue with
    | nil => rw [eq] at ok; cases ok
    | cons item rest =>
      obtain ⟨task,r⟩ := item
      rw [eq] at ok
      obtain ⟨_,test,run⟩ := splitBind ok
      exact ⟨task,r,rest,rfl,guardTrue test,run⟩
  · rintro ⟨task,r,rest,eq,rfl,run⟩
    rw [step,eq]
    simp only [guard,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    exact run

end JsProof.Test262.AsyncPrivateCall
