import ObjectIteratorProposalScanLaws
import ObjectIteratorControlLaws
import ObjectArrayCreate

/-! The chunk and window closures are lazy. A final partial yield
occurs after exhaustion and has no live underlying close continuation.
A full yield still has one. Both capture a fresh array copy. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Objects.Iteration.Proposal.Group
open Assignment.Closing (Hooks close Closed close_iff)
open Helper (Cell Memory Answer phase completed finish finishClose)

structure Machine (S : Type) where
  hooks : Hooks (Cell S)
  outer : Record
  arrayProto : ObjectId
  resultProto : ObjectId

variable {S : Type}

abbrev Output (S : Type) := Option Cursor × Answer S

def complete (m : Machine S) (h : Memory S) : Output S :=
  (none,completed m.resultProto (phase h .completed))

def emit (m : Machine S) : Outcome (Cell S) Notice → Option (Output S)
  | (.normal .found,_) => none
  | (.normal .endOfInput,h) => some (complete m h)
  | (.normal (.yieldArray values continuation),h) => do
    let array ← Arrays.literal (some m.arrayProto) (values.map some)
    let (id,t) := h.allocate array
    return (continuation,finish m.resultProto (.normal (some ⟨.object id,none⟩),t))
  | (.typeError,h) => some (none,finish m.resultProto (.typeError,h))
  | (.throwValue e,h) => some (none,finish m.resultProto (.throwValue e,h))

def cancel (m : Machine S) (h : Memory S) : Option (Output S) := do
  let closed ← close m.hooks h m.outer.iterator (.normal ())
  return (none,finishClose m.resultProto closed)

def demand (m : Machine S) (fuel : Nat) (h : Memory S) : Option Cursor → Option (Output S)
  | none => some (complete m h)
  | some c => (scan m.hooks m.outer fuel c (phase h .executing)).bind (emit m)

def resume (m : Machine S) (fuel : Nat) (h : Memory S) (saved : Option Cursor)
    (op : Helper.Request) : Option (Output S) :=
  match h.extra.phase,op with
  | .executing,_ => some (saved,.typeError,h)
  | .completed,_ => some (none,completed m.resultProto h)
  | .suspendedStart,.leave => cancel m (phase h .completed)
  | .suspendedYield none,.leave =>
    if saved.isSome then cancel m (phase h .executing) else some (complete m h)
  | .suspendedStart,.next | .suspendedYield none,.next => demand m fuel h saved
  | .suspendedYield (some _),_ => none

inductive Cancelled (m : Machine S) (h : Memory S) : Output S → Prop where
  | closes (closed : Closed m.hooks h m.outer.iterator (.normal ()) z) :
      Cancelled m h (none,finishClose m.resultProto z)

inductive Demanded (m : Machine S) (h : Memory S) : Option Cursor → Output S → Prop where
  | exhausted : Demanded m h none (complete m h)
  | observed (visited : Visits m.hooks m.outer c (phase h .executing) z)
      (yields : emit m z = some out) : Demanded m h (some c) out

inductive Resumed (m : Machine S) (h : Memory S) (saved : Option Cursor) :
    Helper.Request → Output S → Prop where
  | busy (running : h.extra.phase = .executing) : Resumed m h saved op (saved,.typeError,h)
  | stopped (ended : h.extra.phase = .completed) :
      Resumed m h saved op (none,completed m.resultProto h)
  | before (initial : h.extra.phase = .suspendedStart)
      (closed : Cancelled m (phase h .completed) out) : Resumed m h saved .leave out
  | after (paused : h.extra.phase = .suspendedYield none) (live : saved.isSome = true)
      (closed : Cancelled m (phase h .executing) out) : Resumed m h saved .leave out
  | final (paused : h.extra.phase = .suspendedYield none) (empty : saved.isSome = false) :
      Resumed m h saved .leave (complete m h)
  | first (initial : h.extra.phase = .suspendedStart) (ran : Demanded m h saved out) :
      Resumed m h saved .next out
  | next (paused : h.extra.phase = .suspendedYield none) (ran : Demanded m h saved out) :
      Resumed m h saved .next out

variable {m : Machine S} {h : Memory S} {saved : Option Cursor} {n : Nat}
  {op : Helper.Request} {out : Output S}

theorem cancel_iff : cancel m h = some out ↔ Cancelled m h out := by
  constructor
  · intro ok
    obtain ⟨z,closed,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .closes (close_iff.mp closed)
  · intro ran
    cases ran with
    | closes closed => rw [cancel,close_iff.mpr closed]; rfl

theorem demanded (ok : demand m n h saved = some out) : Demanded m h saved out := by
  cases saved with
  | none => cases ok; exact .exhausted
  | some c =>
    obtain ⟨_,read,copied⟩ := Assign.bind_some_iff.mp ok
    exact .observed (visited read) copied

theorem resumed (ok : resume m n h saved op = some out) : Resumed m h saved op out := by
  unfold resume at ok
  cases p : h.extra.phase with
  | executing =>
    rw [p] at ok
    cases ok
    exact .busy p
  | completed =>
    rw [p] at ok
    cases ok
    exact .stopped p
  | suspendedStart =>
    rw [p] at ok
    cases op with
    | next => exact .first p (demanded ok)
    | leave => exact .before p (cancel_iff.mp ok)
  | suspendedYield inner =>
    rw [p] at ok
    cases inner with
    | some => cases op <;> cases ok
    | none =>
      cases op with
      | next => exact .next p (demanded ok)
      | leave =>
        cases saved with
        | none => cases ok; exact .final p rfl
        | some c => exact .after p rfl (cancel_iff.mp ok)

end JsProof.Objects.Iteration.Proposal.Group
