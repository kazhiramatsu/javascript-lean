import Test262AsyncGeneratorRequestsInvariant

/-!
The first mismatch throws. Keep every actual and expected argument up to and including that assertion. A bare assert on valueisset requires the Boolean true. Counter checks use the observed variable immediately after its increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
structure Check where
  actual : Async.Value
  expected : Async.Value
  deriving Repr

def Check.ok (t : Check) := t.actual.same t.expected

def passed : List Check → Bool
  | [] => true
  | c :: rest => c.ok && passed rest

def observed : List Check → List Check
  | [] => []
  | c :: rest => if c.ok then c :: observed rest else [c]

theorem observed_ok (xs : List Check) : passed (observed xs) = passed xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [observed]
    cases h : c.ok with
    | true =>
      change passed (c :: observed xs) = _
      rw [passed,passed,ih]
    | false =>
      change passed [c] = _
      rw [passed,passed,passed,h]
      rfl

theorem passed_iff (xs : List Check) :
    passed xs = true ↔ ∀ t ∈ xs, t.actual = t.expected := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons t xs ih =>
    rw [passed,Bool.and_eq_true,Check.ok,Async.Value.same_iff,ih]
    constructor
    · rintro ⟨first,rest⟩ x h
      cases h with
      | head => exact first
      | tail _ inTail => exact rest x inTail
    · intro ok
      exact ⟨ok t (.head _),fun y h => ok y (.tail _ h)⟩

structure Log where
  witnesses : List Check := []
  reads : List Record := []
  order : Nat := 0
  reports : List Async.Value := []
  waiting : List Nat := []
  deriving Repr

def Log.append (s : Log) (tests : List Check) :=
  {s with witnesses := s.witnesses ++ observed tests}

def Log.read (s : Log) (id : Nat) (v : Async.Value) (flag : Bool) :=
  {s with reads := s.reads ++ [(id,AsyncGeneratorQueue.Response.item v flag)]}

def Log.record (s : Log) (v : Async.Value) := {s with reports := s.reports ++ [v]}

structure Actor where
  stream : Stream
  log : Log := {}
  deriving Repr

abbrev Batch := Actor × Ops

def Fields.tests (c : Fields) (n : Nat) (value : Async.Value) (done : Bool) : List Check :=
  [⟨scalar n,.scalar c.order⟩,⟨value,.scalar c.value⟩,⟨.scalar (.flag done),.scalar (.flag c.done)⟩]

def SelectionJob.tests (sel : SelectionJob) (value : Async.Value) (counter : Nat) : List Check :=
  ⟨value,.scalar sel.value⟩ :: match sel.counter with
    | none => []
    | some n => [⟨scalar counter,.scalar n⟩]

def Role.tests (marked : Bool) : Role → List Check
  | .reentrant => [⟨.scalar (.flag marked),.scalar (.flag true)⟩]
  | _ => []

end JsProof.Test262.AsyncGeneratorRequests
