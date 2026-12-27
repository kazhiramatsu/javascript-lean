import Test262AsyncPromiseInputsAcquire

/-!
A dense result is read by source position, independently of job order. The helper checks the exact own status/value/reason fields and SameValue, including object identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open Async (Outcome)
open AsyncPromiseOrder (Rows Group State)
open PromiseMethod (World value lookup)

abbrev Spec := Bool × PromiseMethod.Expr

-- These right operands have no implicit calls and do not allocate.
def fixed (w : World) : PromiseMethod.Expr → Option Async.Value
  | .literal d => some (.scalar d)
  | .read x => w.read x
  | _ => none

structure Record where
  rejected : Bool
  value : Option Async.Value
  reason : Option Async.Value
  deriving Repr

def record : Outcome → Record
  | .fulfilled v => ⟨false,some v,none⟩
  | .rejected v => ⟨true,none,some v⟩

def Record.matches (c : Record) (rejection : Bool) (v : Async.Value) : Bool :=
  c.rejected == rejection &&
    if rejection then c.value.isNone && c.reason.any (fun x => x.same v)
    else c.reason.isNone && c.value.any (fun x => x.same v)

theorem matches_iff (r : Outcome) (b : Bool) (v : Async.Value) :
    (record r).matches b v = true ↔ r = Async.outcome b v := by
  cases r with
  | fulfilled x =>
    cases b with
    | true => constructor <;> intro h <;> cases h
    | false =>
      change x.same v = true ↔ Outcome.fulfilled x = .fulfilled v
      rw [Async.Value.same_iff]
      constructor <;> intro h <;> cases h <;> rfl
  | rejected x =>
    cases b with
    | false => constructor <;> intro h <;> cases h
    | true =>
      change x.same v = true ↔ Outcome.rejected x = .rejected v
      rw [Async.Value.same_iff]
      constructor <;> intro h <;> cases h <;> rfl

def records (w : World) (xs : Rows) (i : Nat) : List Spec → Option Bool
  | [] => some true
  | (b,x)::more => do
    let actual ← PromiseMethod.lookup i xs
    let v ← fixed w x
    if (record actual).matches b v then records w xs (i+1) more else return false

inductive Ordered (w : World) (xs : Rows) : Nat → List Spec → Prop
  | nil (i) : Ordered w xs i []
  | cons {i b x v more} : fixed w x = some v →
      PromiseMethod.lookup i xs = some (Async.outcome b v) →
      Ordered w xs (i+1) more → Ordered w xs i ((b,x)::more)

theorem records_iff (w : World) (xs : Rows) (i : Nat) (items : List Spec) :
    records w xs i items = some true ↔ Ordered w xs i items := by
  constructor
  · induction items generalizing i with
    | nil => intro; exact .nil _
    | cons item more ih =>
      obtain ⟨b,x⟩ := item
      rw [records]
      intro h
      obtain ⟨r,cell,h⟩ := Async.bind_some h
      obtain ⟨v,expected,h⟩ := Async.bind_some h
      cases ok : (record r).matches b v with
      | true =>
        rw [ok] at h
        rw [(matches_iff r b v).mp ok] at cell
        exact .cons expected cell (ih _ h)
      | false => rw [ok] at h; cases h
  · intro h
    induction h with
    | nil => rfl
    | @cons i b x v more expected cell _ ih =>
      rw [records,cell]
      change (fixed w x >>= _) = _
      rw [expected]
      change (if (record (Async.outcome b v)).matches b v then _ else _) = _
      rw [(matches_iff _ _ _).mpr rfl]
      exact ih

def outputArray (origin : Origin) (r : Outcome) : Option Group := do
  let .array _ g := origin | none
  guard ((g.op == .all || g.op == .allSettled) && decide (r = .fulfilled g.value))
  return g

def testInstance (origin : Origin) (r : Outcome) (typeError : Bool) : Bool :=
  match origin with
  | .array .. => false
  | .abrupt _ ex => decide (r = .rejected ex.value) &&
    (ex.kind == .typeError || (!typeError && ex.kind == .ordinaryError))

def inspect (origin : Origin) (s : State) (r : Outcome) : Probe → Option Bool
  | .truth => some (value r).truth
  | .array | .arrayPrototype => some (outputArray origin r).isSome
  | .instanceOf typeError => some (testInstance origin r typeError)
  | .promise name => do return (← s.world.read name).same (.promise origin.cap.dest)
  | .fresh => do return !((value r).same (← s.world.read "arg"))
  | .length n => do return (← outputArray origin r).count == n
  | .cell index x => do
    let g ← outputArray origin r
    guard (g.op == .all && decide (index < g.count))
    let .fulfilled actual ← PromiseMethod.lookup index (s.rows g) | none
    return actual.same (← fixed s.world x)
  | .same x => do return (value r).same (← fixed s.world x)
  | .settled items => do
    let g ← outputArray origin r
    guard (s.world.helpers && g.op == .allSettled)
    if g.count == items.length then records s.world (s.rows g) 0 items else return false

theorem helper_iff (origin : Origin) (s : State) (r : Outcome) (items : List Spec) :
    inspect origin s r (.settled items) = some true ↔
    ∃ g, outputArray origin r = some g ∧ s.world.helpers = true ∧
      g.op = .allSettled ∧ g.count = items.length ∧ Ordered s.world (s.rows g) 0 items := by
  rw [inspect]
  constructor
  · intro h
    obtain ⟨g,array,h⟩ := Async.bind_some h
    obtain ⟨ready,h⟩ := AsyncPromiseIter.guardSome h
    obtain ⟨helper,op⟩ := Bool.and_eq_true_iff.mp ready
    cases eq : g.count == items.length with
    | false => rw [eq] at h; cases h
    | true =>
      rw [eq] at h
      exact ⟨g,array,helper,beq_iff_eq.mp op,Nat.eq_of_beq_eq_true eq,(records_iff ..).mp h⟩
  · rintro ⟨g,array,helper,op,count,ordered⟩
    rw [array]
    change (@guard Option _ (s.world.helpers && g.op == .allSettled) _ >>= _) = some true
    rw [helper,op]
    change (if g.count == items.length then _ else _) = _
    rw [show (g.count == items.length) = true from count ▸ Nat.beq_refl _]
    exact (records_iff ..).mpr ordered

end JsProof.Test262.AsyncPromiseInputs
