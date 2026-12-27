import Test262AsyncNull
import Test262AsyncEdgeComplete

/- Both fulfillment and rejection reach a notification in exactly two
jobs. In particular a throwing getter cannot disappear behind timeout. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncNull
open AsyncEdge (Drains Total pop send delivered allowed)
open Async (unitResult)

def first (p : Program) : World :=
  ⟨.pulling (opened p {}),
   { fresh := 3, queue := [(.resume,ready)],
     table := [(0,.pending [.helper]),(2,.pending []),(1,.settled ready),
               (1,.pending []),(0,.pending [])] }⟩

def middle (p : Program) : World :=
  ⟨.waiting (summary p),(pop (first p)).tasks.notify 0 [.helper] (report p).result⟩

def terminal (p : Program) : Phase :=
  .notified (summary p) (forward (report p).result)

def last (p : Program) : World :=
  ⟨terminal p,(pop (middle p)).tasks.notify 2 [] unitResult⟩

theorem initial_state (p : Program) : p.driver.launch = some (first p) := rfl

theorem supported (p : Program) : (report p).result.supported = true := by
  unfold report
  cases p.getter with
  | flag | raises => rfl
  | null | undef =>
    dsimp only [compare]
    split
    · dsimp only; split <;> rfl
    · rfl

theorem next_state (p : Program) :
    p.driver.engine.handle (pop (first p)) (.resume,ready) = some (middle p) := by
  change send (pop (first p)).tasks (resume p (opened p {}) ready) = _
  rw [resumed]
  exact delivered (s := (pop (first p)).tasks) (id := 0) (ks := [.helper])
    (Phase.waiting (summary p)) rfl (supported p)

theorem helper_step (seen : Snapshot) :
    helper seen seen.report.result =
      some (.notified seen (forward seen.report.result),[.settle 2 unitResult]) := by
  rw [helper,allowed rfl]
  rfl

theorem terminal_state (p : Program) :
    p.driver.engine.handle (pop (middle p)) (.helper,(report p).result) = some (last p) := by
  change send (pop (middle p)).tasks (helper (summary p) (summary p).report.result) = _
  rw [helper_step]
  exact delivered (s := (pop (middle p)).tasks) (id := 2) (ks := []) (r := unitResult)
    (terminal p) rfl rfl

theorem handled (p : Program) : (last p).tasks.unhandled = [] := by
  change (if (report p).result.isRejection && false then [0] else []) = []
  cases (report p).result.isRejection <;> rfl

theorem total (p : Program) : Total p.driver 2 (terminal p) := by
  refine ⟨first p,initial_state p,?_⟩
  apply Drains.next (js := []) rfl (next_state p)
  apply Drains.next (js := []) rfl (terminal_state p)
  exact Drains.idle (s := last p) rfl (handled p)

def Matches (p : Program) : Prop :=
  (p.getter = .null ∨ p.getter = .undef) ∧
    p.expectedIterations = 1 ∧ p.expectedGets = 1

theorem acceptance_iff {p : Program} (safe : p.SafeInput) :
    p.driver.accept (terminal p) = true ↔ Matches p := by
  change decide (forward (report p).result = Async.undef) = true ↔ _
  constructor
  · intro h
    obtain ⟨g,i,j,_⟩ := comparison safe (of_decide_eq_true h)
    exact ⟨g,i,j⟩
  · rintro ⟨mode,i,j⟩
    have same : report p = compare p (closed p {}).extra := by
      unfold report
      rcases mode with null | undef
      · rw [null]
      · rw [undef]
    have one : AsyncEdge.Safe (some 1) := by decide
    rw [same,compare,i,j]
    let x : Check := ⟨.iterations,1,1⟩
    let y : Check := ⟨.gets,1,1⟩
    have a : x.holds = true := (check_one .iterations one).mpr rfl
    have b : y.holds = true := (check_one .gets one).mpr rfl
    change decide (forward (if x.holds then Report.mk [x,y] (if y.holds then unitResult else failed)
      else Report.mk [x] failed).result = Async.undef) = true
    rw [a,b]
    rfl

theorem complete {p : Program} (safe : p.SafeInput) :
    (p.driver.Passes ↔ Matches p) ∧ (p.check = true ↔ Matches p) :=
  ⟨(total p).passes_iff.trans (acceptance_iff safe),
    (total p).check_iff.trans (acceptance_iff safe)⟩

theorem from_matches {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse tokens = some p)
    (correct : Matches p) (strict : Bool) :
    Pass strict (script strict src) :=
  pass bind comment tokenized parsed ((complete (parse_safe parsed)).2.mpr correct) strict

end JsProof.Test262.AsyncNull
