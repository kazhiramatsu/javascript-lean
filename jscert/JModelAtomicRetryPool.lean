import JModelAsyncWaitInput
import Test262AtomicRetry
import FlowSeries

/-!
Validate each move against the current pool. An unsuccessful notify
leaves the live pool unchanged. A successful command must name the
agent selected by the queue, using the current program counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRetryPool
open Test262 Test262.AtomicRetry
open Flow.Linear (Code machine fetch insist)
open AsyncWaitInput (fetch_iff guard_iff)
variable {m : Mode} {p q : Pool} {c : AtomicRetry.Command}
    {cs : List AtomicRetry.Command}

def move (m : Mode) (c : AtomicRetry.Command) : Code Pool Unit :=
  .read fun pool =>
    match c with
    | .park who => fetch (pool.insert who) fun next => .write next (.done ())
    | .miss => insist pool.live <| insist (decide (pool.grant m = none)) (.done ())
    | .wake who => fetch (pool.grant m) fun (first,next) =>
        insist (decide (first = who)) (.write next (.done ()))

theorem move_iff : Flow.Runs machine (move m c) p () q ↔ Move m p c q := by
  rw [move,Flow.Runs.read_iff]
  cases c with
  | park x =>
    rw [fetch_iff]
    constructor
    · rintro ⟨next,ok,last⟩
      obtain ⟨_,rfl⟩ := Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp last)
      exact .park ok
    · intro h
      cases h with
      | park ok => exact ⟨_,ok,.write .done⟩
  | miss =>
    rw [guard_iff,guard_iff,decide_eq_true_eq,Flow.Runs.done_iff]
    constructor
    · rintro ⟨live,no,_,rfl⟩
      exact .miss live no
    · intro h
      cases h with
      | miss live no => exact ⟨live,no,rfl,rfl⟩
  | wake x =>
    rw [fetch_iff]
    constructor
    · rintro ⟨⟨first,next⟩,hit,tail⟩
      obtain ⟨same,last⟩ := guard_iff.mp tail
      obtain ⟨_,rfl⟩ := Flow.Runs.done_iff.mp (Flow.Runs.write_iff.mp last)
      cases of_decide_eq_true same
      exact .wake hit
    · intro h
      cases h with
      | wake hit => exact ⟨_,hit,guard_iff.mpr ⟨decide_eq_true rfl,.write .done⟩⟩

def Path (m : Mode) (p : Pool) (cs : List AtomicRetry.Command) (q : Pool) :=
  Flow.Runs machine (Flow.Series.compile (move m) cs) p () q

theorem path_iff : Path m p cs q ↔ Steps m p cs q := by
  unfold Path
  induction cs generalizing p with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun h => h ▸ .nil,fun h => by cases h; rfl⟩
  | cons c rest ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨mid,first,tail⟩
      exact .cons (move_iff.mp first) (ih.mp tail)
    · intro h
      cases h with
      | cons first tail => exact ⟨_,move_iff.mpr first,ih.mpr tail⟩

theorem append {xs ys : List AtomicRetry.Command} :
    Path m p (xs ++ ys) q ↔ ∃ u, Path m p xs u ∧ Path m u ys q :=
  Flow.Series.append

end JsProof.JSCert.Registered.AtomicRetryPool
