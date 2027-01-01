import FlowAsyncRequestsStart
import Test262AsyncGeneratorRequestsGatherRules

/-!
Log the actual value and every assertion up to and including the first
failure. A failed role check prevents both the order increment and the
field checks. A nested generator call occurs only after both succeed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRequestsComposition
open AsyncGeneratorRequests
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def probe : List Check → Code Log Bool
  | [] => .done true
  | c :: cs => .read fun s =>
    .write {s with witnesses := s.witnesses ++ [c]}
      (if c.ok then probe cs else .done false)

theorem probe_eq (tests : List Check) (s : Log) :
    effect (probe tests) s = some (passed tests,s.append tests) := by
  induction tests generalizing s with
  | nil => rw [Log.append,observed,List.append_nil]; rfl
  | cons c cs ih =>
    rw [probe,effect,effect,passed,Log.append,observed]
    cases c.ok with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,ih,Log.append,List.append_assoc]
      rfl

theorem probe_stop (s : Log) (c : Check) (rest : List Check) (bad : c.ok = false) :
    Runs machine (probe (c :: rest)) s false {s with witnesses := s.witnesses ++ [c]} := by
  rw [Flow.Linear.runs_iff,probe_eq,passed,Log.append,observed,bad]
  rfl

def follow (fresh : Nat) (s : Actor) : Role → Code World Batch
  | .early last =>
    (isolate s.stream (submit fresh)).bind fun (ops,next) =>
      let dest := nextId fresh ops
      .done (⟨next,s.log⟩,ops ++ (watch dest ⟨2,fresh,last,.simple⟩ ++ finish 2 dest (dest+1) .report))
  | _ => .done (s,[])

theorem follow_eq (fresh s role w) :
    effect (follow fresh s role) w = some (nextWatch fresh s role,w) := by
  cases role with
  | early =>
    rw [follow,Flow.Linear.sequence,Flow.Linear.isolate_eq,submit_eq]
    rfl
  | simple | reentrant => rfl

def observe (fresh : Nat) (s : Actor) (child : Nat) (c : Expect)
    (v : Async.Value) (d : Bool) : Code World Batch :=
  (isolate (s.log.read c.request v d) (probe (c.role.tests s.stream.marked))).bind fun (ok,log) =>
    if ok then
      let ordinal := log.order + 1
      (isolate log (probe (c.watch.tests ordinal v d))).bind fun (passed,after) =>
        let current := Actor.mk s.stream {after with order := ordinal}
        if passed then
          (follow fresh current c.role).bind fun (result,ops) =>
            .done (result,ops ++ [.settle child Async.unitResult])
        else .done (mismatch current child)
    else .done (mismatch ⟨s.stream,log⟩ child)

theorem observe_eq (f s child c v d w) :
    effect (observe f s child c v d) w = some (callback f s child c v d,w) := by
  rw [observe,Flow.Linear.sequence,Flow.Linear.isolate_eq,probe_eq,callback]
  dsimp only [Bind.bind,Option.bind,Option.map]
  cases passed (c.role.tests s.stream.marked) with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,Flow.Linear.sequence,Flow.Linear.isolate_eq,probe_eq]
    dsimp only [Bind.bind,Option.bind,Option.map]
    cases passed (c.watch.tests (((s.log.read c.request v d).append
        (c.role.tests s.stream.marked)).order+1) v d) with
    | false => rfl
    | true => rw [ite_eq_left rfl,Flow.Linear.sequence,follow_eq]; rfl

theorem callback {f s child c v d w a ops u} :
    Runs machine (observe f s child c v d) w (a,ops) u ↔
      Callback f s child c v d a ops ∧ w = u := by
  rw [Flow.Linear.runs_iff,observe_eq,Option.some.injEq,Prod.mk.injEq,callback_iff]

def choose (s : Actor) (cap : Nat) (x : SelectionJob) (rest : List SelectionJob)
    (v : Async.Value) (d : Bool) : Code World Batch :=
  (isolate (s.log.read x.request v d) (probe (x.tests v s.stream.counter))).bind fun (ok,log) =>
    let next := Actor.mk s.stream log
    if ok then .done (next,awaitValues cap rest)
    else .done (mismatch next cap)

theorem choose_eq (s cap x rest v d w) :
    effect (choose s cap x rest v d) w = some (selected s cap x rest v d,w) := by
  rw [choose,Flow.Linear.sequence,Flow.Linear.isolate_eq,probe_eq,selected]
  dsimp only [Bind.bind,Option.bind,Option.map]
  cases passed (x.tests v s.stream.counter) <;> rfl

theorem choice {s cap x rest v d w a ops u} :
    Runs machine (choose s cap x rest v d) w (a,ops) u ↔
      Choice s cap x rest v d a ops ∧ w = u := by
  rw [Flow.Linear.runs_iff,choose_eq,Option.some.injEq,Prod.mk.injEq,choice_iff]

end JsProof.Test262.AsyncRequestsComposition
