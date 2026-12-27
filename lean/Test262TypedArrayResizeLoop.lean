import Test262TypedArrayResizeTrace

/-! The first two method calls run outside their catches. The last
handler selects an exception constructor. A normal final call reaches
the explicit Test262Error in the assertion closure. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayResize
open Objects TypedArrays TypedArraySetup

structure Schedule where
  first : Bool
  second : Bool
  last : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

structure History where
  first : Event
  second : Event
  last : Event
  deriving Repr, Lean.ToExpr, DecidableEq

def chosen (p : Program) (e : Event) : Exception :=
  if e.success then p.resized else p.caught

def caught (e : Event) : Exception :=
  if e.outcome.normalExit then .testError else .typeError

structure Executes (p : Program) (k : Element) (r : Schedule) (h : History) : Prop where
  first : Occurs p.setup k (p.setup.extent k) p.first r.first h.first
  next : h.first.outcome.normalExit = true
  second : Occurs p.setup k h.first.extent p.second r.second h.second
  again : h.second.outcome.normalExit = true
  last : Occurs p.setup k h.second.extent p.last r.last h.last
  expected : chosen p h.last = caught h.last

def Program.valid (p : Program) : Bool :=
  p.setup.valid && (p.first.valid && (p.second.valid && p.last.valid))

def run (p : Program) (k : Element) (r : Schedule) : Option History :=
  let a := dispatch p.setup k (p.setup.extent k) p.first r.first
  if a.outcome.normalExit then
    let b := dispatch p.setup k a.extent p.second r.second
    if b.outcome.normalExit then
      let c := dispatch p.setup k b.extent p.last r.last
      if chosen p c = caught c then some ⟨a,b,c⟩ else none
    else none
  else none

variable {p : Program} {k : Element} {r : Schedule} {h : History}

theorem valid_iff : p.valid = true ↔
    p.setup.valid = true ∧ p.first.valid = true ∧ p.second.valid = true ∧ p.last.valid = true := by
  rw [Program.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]

theorem run_iff (valid : p.valid = true) :
    run p k r = some h ↔ Executes p k r h := by
  obtain ⟨_,a,b,c⟩ := valid_iff.mp valid
  rw [run]
  dsimp only
  constructor
  · intro done
    split at done
    · rename_i first
      split at done
      · rename_i next
        split at done
        · rename_i final
          cases done
          exact ⟨(dispatch_iff a).mp rfl,first,(dispatch_iff b).mp rfl,next,
            (dispatch_iff c).mp rfl,final⟩
        · cases done
      · cases done
    · cases done
  · intro done
    rw [(dispatch_iff a).mpr done.first,ite_eq_left done.next,
      (dispatch_iff b).mpr done.second,ite_eq_left done.again,
      (dispatch_iff c).mpr done.last,ite_eq_left done.expected]

theorem Executes.unique (ok : p.valid = true) (done : Executes p k r h)
    {other : History} (another : Executes p k r other) : h = other :=
  Option.some.inj (((run_iff ok).mpr done).symm.trans ((run_iff ok).mpr another))

theorem Executes.failed_last (ok : p.valid = true) (done : Executes p k r h)
    (same : p.last.method = p.second.method) (failed : h.last.success = false) :
    h.last.extent = h.second.extent ∧ h.last.outcome = h.second.outcome ∧
      p.caught = .testError := by
  have still := done.last.unchanged failed
  obtain ⟨_,_,b,c⟩ := valid_iff.mp ok
  have old := (applied_iff (Bool.and_eq_true _ _ |>.mp b).2).mpr done.second.method
  have current := (applied_iff (Bool.and_eq_true _ _ |>.mp c).2).mpr done.last.method
  rw [same,still,old] at current
  have expected := done.expected
  rw [chosen,failed,caught,← current,done.again] at expected
  exact ⟨still,current.symm,expected⟩

theorem Executes.shortened (done : Executes p k r h) (success : h.last.success = true)
    (short : h.last.extent.bytes < p.setup.endByte k) :
    h.last.outcome = .bounds ∧ p.resized = .typeError := by
  have bad := (done.last.validation_first short).1
  have expected := done.expected
  rw [chosen,success,caught,bad] at expected
  exact ⟨bad,expected⟩

def History.heap (h : History) (s : Setup) (k : Element) (little : Bool)
    (initial : DataViews.Bytes) : DataViews.Bytes :=
  let first := h.first.commit s k little (s.extent k) initial
  let second := h.second.commit s k little h.first.extent first
  h.last.commit s k little h.second.extent second

theorem History.zeroes (h : History) (s : Setup) (k : Element) (little : Bool)
    {initial : DataViews.Bytes} (zero : ZeroBlock initial) :
    ZeroBlock (h.heap s k little initial) :=
  preserved _ _ _ _ _ (preserved _ _ _ _ _ (preserved _ _ _ _ _ zero))

theorem History.unrelated (h : History) (s : Setup) (k : Element) (little : Bool)
    (initial : DataViews.Bytes) {id : ObjectId} (other : id ≠ TypedArrayStates.bufferId)
    (i : Nat) : h.heap s k little initial id i = initial id i := by
  rw [History.heap]
  dsimp only
  rw [frame _ _ _ _ _ _ other,frame _ _ _ _ _ _ other,frame _ _ _ _ _ _ other]

end JsProof.Test262.TypedArrayResize
