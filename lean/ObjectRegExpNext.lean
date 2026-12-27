import ObjectRegExpAdvance

/-! One generator request from the captured matcher. A global match
observes entry 0 with an ordinary Get and ToString. Only an empty
string advances lastIndex. Exhaustion, single-result suspension and
abrupt completion have distinct continuations. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpExec
open Values (Text)
open Outcome (after Follows)

structure Request where
  receiver : ObjectId
  subject : Text
  global : Bool
  unicode : Bool

inductive Phase where
  | active | afterSingle | completed
  deriving Repr, Lean.ToExpr, DecidableEq

variable {S : Type} {ops : Ops S} {q : Request} {h : Heap S}

def advanceIfEmpty (ops : Ops S) (q : Request) (i : ObjectId)
    (s : Text) (h : Heap S) : Option (Outcome S (Option ObjectId)) :=
  if s.isEmpty then bump ops q.subject q.unicode q.receiver i h else some (.normal (some i),h)

inductive Advanced (ops : Ops S) (q : Request) (i : ObjectId)
    (s : Text) (h : Heap S) : Outcome S (Option ObjectId) → Prop where
  | nonempty : s ≠ [] → Advanced ops q i s h (.normal (some i),h)
  | empty : s = [] → Bumped ops q.subject q.unicode q.receiver i h out →
      Advanced ops q i s h out

theorem advance_iff : advanceIfEmpty ops q i s h = some out ↔ Advanced ops q i s h out := by
  constructor
  · cases s with
    | nil => exact fun hit => .empty rfl (bump_iff.mp hit)
    | cons => intro eq;cases eq;exact .nonempty (by intro no;cases no)
  · intro proof
    cases proof with
    | nonempty yes => cases s <;> first | contradiction | rfl
    | empty eq done => subst s;exact bump_iff.mpr done

def finish (ops : Ops S) (q : Request) : Option ObjectId → Heap S →
    Option (Outcome S (Option ObjectId))
  | none,h => some (.normal none,h)
  | some i,h =>
    if q.global then
      after (get ops h i zeroKey) fun value t =>
        after (Strings.toText ops.strings t value) (advanceIfEmpty ops q i)
    else some (.normal (some i),h)

inductive Finished (ops : Ops S) (q : Request) :
    Option ObjectId → Heap S → Outcome S (Option ObjectId) → Prop where
  | absent : Finished ops q none before (.normal none,before)
  | single : q.global = false → Finished ops q (some i) before (.normal (some i),before)
  | repeated : q.global = true →
      Follows (Read ops before i zeroKey) (fun value t =>
        Follows (Strings.Coerced ops.strings t value .string ops.strings.codec.asText)
          (Advanced ops q i)) out → Finished ops q (some i) before out

theorem finish_iff : finish ops q matchId h = some out ↔ Finished ops q matchId h out := by
  constructor
  · cases matchId with
    | none => intro ok;cases ok;exact .absent
    | some i =>
      rw [finish]
      split
      next yes =>
        intro hit
        exact .repeated yes ((Outcome.after_iff (fun _ => read_iff)
          (fun _ _ => Outcome.after_iff (fun _ => Strings.coerce_iff)
            (fun _ _ => advance_iff))).mp hit)
      next no => intro eq;cases eq;exact .single (Bool.eq_false_iff.mpr no)
  · intro proof
    cases proof with
    | absent => rfl
    | single no => rw [finish,no];rfl
    | repeated yes done =>
      rw [finish,ite_eq_left yes]
      exact (Outcome.after_iff (fun _ => read_iff)
        (fun _ _ => Outcome.after_iff (fun _ => Strings.coerce_iff)
          (fun _ _ => advance_iff))).mpr done

def request (ops : Ops S) (q : Request) (h : Heap S) : Phase →
    Option (Outcome S (Option ObjectId))
  | .active => after (run ops h q.receiver q.subject) (finish ops q)
  | .afterSingle | .completed => some (.normal none,h)

inductive Requested (ops : Ops S) (q : Request) (h : Heap S) :
    Phase → Outcome S (Option ObjectId) → Prop where
  | completed : Requested ops q h .completed (.normal none,h)
  | last : Requested ops q h .afterSingle (.normal none,h)
  | active : Follows (Executes ops h q.receiver q.subject) (Finished ops q) out →
      Requested ops q h .active out

theorem request_iff : request ops q h phase = some out ↔ Requested ops q h phase out := by
  constructor
  · cases phase with
    | completed => intro eq;cases eq;exact .completed
    | afterSingle => intro eq;cases eq;exact .last
    | active =>
      rw [request,Outcome.after_iff (fun _ => run_iff) (fun _ _ => finish_iff)]
      exact .active
  · intro proof
    cases proof with
    | completed | last => rfl
    | active active =>
      rw [request,Outcome.after_iff (fun _ => run_iff) (fun _ _ => finish_iff)]
      exact active

def continuation (q : Request) : Completion (Option ObjectId) → Phase
  | .normal (some _) => if q.global then .active else .afterSingle
  | _ => .completed

theorem stopped (ops : Ops S) (q : Request) (e : Value) (h : Heap S) :
    request ops q h (continuation q (.throwValue e)) = some (.normal none,h) ∧
    request ops q h (continuation q .typeError) = some (.normal none,h) := ⟨rfl,rfl⟩

theorem single (no : q.global = false)
    (success : Executes ops h q.receiver q.subject (.normal (some i),t)) :
    Requested ops q h .active (.normal (some i),t) :=
  .active (.normal success (.single no))

theorem unique (a : Requested ops q h phase x) (b : Requested ops q h phase y) :
    x = y := Option.some.inj ((request_iff.mpr a).symm.trans (request_iff.mpr b))

end JsProof.Objects.RegExpExec
