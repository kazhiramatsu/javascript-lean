import FlowProxyMatch
import ObjectHasInstanceWalk

/-!
A prototype read can have arbitrary effects. The only consistency
premise concerns the current read and the next *reachable* read.
An unsuccessful lookup in the model cannot be replaced by a finite
machine run. A successful lookup preserves both exceptions and state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Instance
open Objects (Outcome)
open Objects.HasInstance (Read Visited)
open Objects.Prototypes (encode)
open Proxy (Agrees lift)

variable {m : Module} {s t : World} {i j p : Nat} {r : Reply} {n : Nat}
  {h : Heap} {a : Objects.Completion (Option Nat)} {input : Read Slots}
  {domain : World → Nat → Prop}

def parent (i : Nat) : Action Val := .send (.intercept i .prototype)
def search (i p : Nat) : Action Val := .send (.instanceStep i p)

theorem search_iff :
    Runs (system m) (search i p) s r t ↔ Runs (system m) (walk i p) s r t := by
  rw [search,Runs.send_iff]
  exact ⟨And.right,fun h => ⟨trivial,h⟩⟩

structure WalkModel (m : Module) (input : Read Slots) (p : Nat)
    (domain : World → Nat → Prop) : Prop where
  step : ∀ {s i}, domain s i →
    Agrees (system m) (parent i) s ((input s.heap i).map (Outcome.map encode))
  closed : ∀ {s i j h}, domain s i →
    input s.heap i = some (.normal (some j),h) → j ≠ p → domain {s with heap := h} j

theorem WalkModel.parent_run (model : WalkModel m input p domain)
    (ok : domain s i) (step : input s.heap i = some (a,h)) :
    Runs (system m) (parent i) s (lift (a.map encode)) {s with heap := h} := by
  have actual := model.step ok
  rw [step] at actual
  exact actual

theorem WalkModel.read_back (model : WalkModel m input p domain)
    (ok : domain s i) (step : Runs (system m) (parent i) s r t) :
    ∃ a h, input s.heap i = some (a,h) ∧
      r = lift (a.map encode) ∧ t = {s with heap := h} := by
  obtain ⟨out,heap,seen,rfl,rfl⟩ := (model.step ok).iff.mp step
  cases get : input s.heap i with
  | none => rw [get] at seen; cases seen
  | some pair =>
    obtain ⟨v,u⟩ := pair
    rw [get] at seen
    cases seen
    exact ⟨_,_,rfl,rfl,rfl⟩

theorem WalkModel.forward (model : WalkModel m input p domain) {out : Outcome Slots Bool}
    (visited : Visited input p h i out) (atStart : s.heap = h) (ok : domain s i) :
    Runs (system m) (search i p) s (lift (out.1.map flag)) {s with heap := out.2} := by
  induction visited generalizing s with
  | fault seen =>
    subst_vars
    exact search_iff.mpr (Runs.aborted (model.parent_run ok seen))
  | thrown seen =>
    subst_vars
    exact search_iff.mpr (Runs.aborted (model.parent_run ok seen))
  | absent seen =>
    subst_vars
    exact search_iff.mpr ((model.parent_run ok seen).thenDo .done)
  | found seen =>
    subst_vars
    apply search_iff.mpr
    unfold walk
    refine (model.parent_run ok seen).thenDo ?_
    dsimp [lift,Objects.Completion.map,encode]
    rw [ite_eq_left rfl]
    exact .done
  | link seen ne _ ih =>
    subst_vars
    apply search_iff.mpr
    unfold walk
    refine (model.parent_run ok seen).thenDo ?_
    dsimp [lift,Objects.Completion.map,encode]
    rw [ite_eq_right ne]
    exact ih rfl (model.closed ok seen ne)

def afterParent (p : Nat) : Reply → Action Val
  | .error e => Act.stop e
  | .ok (.primitive .null) => Act.pure (flag false)
  | .ok (.object j) =>
    if j = p then Act.pure (flag true) else search j p
  | _ => .blocked "invalid prototype result"

theorem split_step
    (hit : run (expand m) n (search i p) s = .done r t) :
    ∃ k < n, ∃ v u, Runs (system m) (parent i) s v u ∧
      run (expand m) k (afterParent p v) u = .done r t := by
  cases n with
  | zero => cases hit
  | succ n =>
    rw [search,Plan.send,run] at hit
    rw [show expand m (.instanceStep i p) = walk i p from rfl] at hit
    cases got : run (expand m) n (walk i p) s with
    | blocked | exhausted => rw [got] at hit; cases hit
    | done ans state =>
      rw [got] at hit
      cases n with
      | zero => cases hit
      | succ k =>
        cases hit
        refine ⟨k,Nat.lt_succ_of_le (Nat.le_succ _),?_⟩
        rw [walk,Act.bind,Plan.send,Plan.bind,run] at got
        cases read : run (expand m) k (expand m (.intercept i .prototype)) s with
        | blocked | exhausted => rw [read] at got; cases got
        | done v u =>
          rw [read] at got
          refine ⟨v,u,Runs.send_iff.mpr ⟨trivial,run_sound (m := system m) read⟩,?_⟩
          cases v with
          | error => exact got
          | ok x =>
            cases x with
            | object | symbol => exact got
            | primitive x => cases x <;> exact got

private theorem depth {P : Nat → Prop} (n : Nat)
    (step : ∀ k, (∀ l, l < k → P l) → P k) : P n := by
  have bound : ∀ b, ∀ k, k < b → P k := by
    intro b
    induction b with
    | zero => intro k lt; exact False.elim (Nat.not_lt_zero k lt)
    | succ b ih =>
      intro k lt
      exact step k (fun l le => ih l (Nat.lt_of_lt_of_le le (Nat.le_of_lt_succ lt)))
  exact bound (n+1) n (Nat.lt_succ_self _)

theorem WalkModel.reverse_run (model : WalkModel m input p domain)
    (ok : domain s i) (hit : run (expand m) n (search i p) s = .done r t) :
    ∃ b h, Visited input p s.heap i (b,h) ∧
      r = lift (b.map flag) ∧ t = {s with heap := h} := by
  induction n using depth generalizing i s with
  | step n ih =>
    obtain ⟨k,lt,v,u,first,rest⟩ := split_step hit
    obtain ⟨a,w,step,rfl,rfl⟩ := model.read_back ok first
    have finished := run_sound (m := system m) rest
    cases a with
    | typeError =>
      change Runs _ (.done _) _ _ _ at finished
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp finished
      exact ⟨_,_,.fault step,rfl,rfl⟩
    | throwValue =>
      change Runs _ (.done _) _ _ _ at finished
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp finished
      exact ⟨_,_,.thrown step,rfl,rfl⟩
    | normal val =>
      cases val with
      | none =>
        change Runs _ (.done _) _ _ _ at finished
        obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp finished
        exact ⟨_,_,.absent step,rfl,rfl⟩
      | some j =>
        dsimp only [Objects.Completion.map,encode,lift,afterParent] at finished rest
        rcases Decidable.em (j = p) with same | same
        · subst j
          rw [ite_eq_left rfl] at finished
          obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp finished
          exact ⟨_,_,.found step,rfl,rfl⟩
        · rw [ite_eq_right same] at rest
          obtain ⟨b,h,tail,eq,last⟩ := ih k lt (model.closed ok step same) rest
          exact ⟨b,h,.link step same tail,eq,last⟩

theorem WalkModel.search_iff (model : WalkModel m input p domain) (ok : domain s i) :
    Runs (system m) (search i p) s r t ↔
      ∃ b h, Visited input p s.heap i (b,h) ∧
        r = lift (b.map flag) ∧ t = {s with heap := h} := by
  constructor
  · intro h
    obtain ⟨n,enough⟩ := h.complete
    exact model.reverse_run ok (enough n (Nat.le_refl n))
  · rintro ⟨b,h,seen,rfl,rfl⟩
    exact model.forward seen rfl ok

end JsProof.Flow.Instance
