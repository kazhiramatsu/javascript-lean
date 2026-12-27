import Test262PromiseBirthLaws

/-!
The event stream preserves the expected errors in source order. Every successfully completed construction adds one pending promise. Earlier promises, the queue, the host rejection list and every previously claimed cell are preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBirth
open Async (bind_some)
open GeneratorMeta (guarded entrust)

structure Result where
  final : State
  history : List Receipt := []
  deriving Repr

def Result.prepend (t : Result) (row : Receipt) : Result :=
  {t with history := row :: t.history}

def pendingCount : List Action → Nat
  | [] => 0
  | a :: xs => (if a.expected.isSome then 0 else 1) + pendingCount xs

def advance (s : Memory) : List Action → Memory
  | [] => s
  | a :: xs => advance (if a.expected.isSome then s else s.allocate) xs

def execute (strict : Bool) (s : State) : List Action → Option Result
  | [] => some {final := s}
  | a :: rest => do
    let r ← construct strict s a.request
    guard (decide (r.event.failure = a.expected))
    let t ← execute strict r.after rest
    return t.prepend r

inductive Steps (strict : Bool) : State → List Action → Result → Prop where
  | done {s} : Steps strict s [] {final := s}
  | next {s r t a rest} : Construct strict s a.request r →
    r.event.failure = a.expected → Steps strict r.after rest t →
    Steps strict s (a :: rest) (t.prepend r)

variable {strict : Bool} {s : State} {xs : List Action} {t : Result}

theorem thenSome {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : β}
    (eq : x = some a) (ok : f a = some b) : x.bind f = some b := by
  rw [eq]
  exact ok

theorem Steps.complete (steps : Steps strict s xs t) : execute strict s xs = some t := by
  induction steps with
  | done => rfl
  | next run ok _ ih =>
    rw [execute]
    apply thenSome run.complete
    apply thenSome (entrust (decide_eq_true ok))
    exact thenSome ih rfl

theorem steps_iff : execute strict s xs = some t ↔ Steps strict s xs t := by
  refine ⟨?_,Steps.complete⟩
  intro ok
  induction xs generalizing s t with
  | nil => cases ok; exact .done
  | cons a xs ih =>
    rw [execute] at ok
    obtain ⟨r,first,ok⟩ := bind_some ok
    obtain ⟨_,want,ok⟩ := bind_some ok
    obtain ⟨u,rest,ok⟩ := bind_some ok
    cases ok
    exact .next (construct_iff.mp first) (of_decide_eq_true (guarded want)) (ih rest)

theorem Steps.unique {u} (a : Steps strict s xs t) (b : Steps strict s xs u) : t = u :=
  Option.some.inj (a.complete.symm.trans b.complete)

theorem Steps.history (run : Steps strict s xs t) :
    t.history.map (fun r => r.event.failure) = xs.map Action.expected := by
  induction run with
  | done => rfl
  | next _ ok _ ih =>
    rw [Result.prepend,List.map_cons,List.map_cons,ok,ih]

theorem Steps.ledger (run : Steps strict s xs t) :
    t.final.memory = advance s.memory xs := by
  induction run with
  | done => rfl
  | next first same _ ih =>
    exact ih.trans (by rw [first.issued,same,advance])

theorem advance_total (m : Memory) (code : List Action) :
    (advance m code).tasks.fresh = m.tasks.fresh + pendingCount code ∧
    (advance m code).tasks.queue = m.tasks.queue ∧
    (advance m code).tasks.unhandled = m.tasks.unhandled ∧
    (advance m code).claimed = m.claimed := by
  induction code generalizing m with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a rest ih =>
    rw [advance,pendingCount]
    cases a.expected.isSome with
    | true => rw [ite_eq_left rfl,ite_eq_left rfl,Nat.zero_add]; exact ih m
    | false => rw [← Nat.add_assoc]; exact ih m.allocate

theorem advance_before (m : Memory) (code : List Action) (i : Nat) (old : i < m.tasks.fresh) :
    (advance m code).tasks.lookup i = m.tasks.lookup i := by
  induction code generalizing m with
  | nil => rfl
  | cons a rest ih =>
    rw [advance]
    cases a.expected.isSome with
    | true => exact ih m old
    | false =>
      exact (ih m.allocate (Nat.lt_succ_of_lt old)).trans (m.tasks.alloc_preserves i old)

theorem advance_after (m : Memory) (code : List Action) (i : Nat) (low : m.tasks.fresh ≤ i)
    (high : i < m.tasks.fresh + pendingCount code) :
    (advance m code).tasks.lookup i = some (.pending []) := by
  induction code generalizing m with
  | nil => exact False.elim ((Nat.not_lt_of_ge low) high)
  | cons a rest ih =>
    rw [advance]
    rw [pendingCount] at high
    cases eq : a.expected.isSome <;> rw [eq] at high
    · rw [← Nat.add_assoc] at high
      by_cases same : m.tasks.fresh = i
      · subst i
        exact (advance_before m.allocate rest _ (Nat.lt_succ_self _)).trans m.tasks.allocated
      · exact ih m.allocate (Nat.lt_of_le_of_ne low same) high
    · rw [ite_eq_left rfl,Nat.zero_add] at high
      exact ih m low high

end JsProof.Test262.PromiseBirth
