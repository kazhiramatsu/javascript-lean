import Test262TemporalZonePrototypeOptions

/-!
Compute civil time from the UTC epoch, checking it maps back to the
same instant. Date methods project the date and Duration.round keeps the
zoned coordinate. The empty log assertion supplies no result values.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonePrototype
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Op Live Ready)
open TemporalPartialAccess (replace Outside)
open TemporalInvalid.Example (ctor box)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open TemporalText (Fresh Returned)
open Rounding (Civil)
open TemporalPrecision (Pristine Bag Seen)

inductive Task where
  | fromValue
  | compare (first : Bool) (input : Input)
  | member (input : Input)
  deriving Lean.ToExpr, Repr

def Task.first : Task → Bool
  | .compare first _ => first
  | _ => false

def target (op : TemporalInvalid.Op) : Site := ⟨if op = .round then .duration else .date, op⟩

theorem family (op : TemporalInvalid.Op) : FamilyOK (target op) := by
  unfold FamilyOK target
  split <;> first | exact .inl rfl | exact .inr rfl

def literal (f : Family) (x : Input) : Option (Option Payload) := do
  guard (x.family = f)
  return some (← x.evaluate)

def operand (op : TemporalInvalid.Op) : Task → Option (Option Payload)
  | .fromValue => if op = .fromString then some none else none
  | .compare _ x => if op = .compare then literal .date x else none
  | .member x => do
    guard (op = .equals ∨ op = .since ∨ op = .until ∨ op = .round)
    literal (target op).family x

def result (op : TemporalInvalid.Op) (first : Bool) (n : Int) (a : Civil) (other : Option Payload) :
    Option ISO.Result := do
  if op = .round then
    let some (.duration d) := other | none
    return .value ⟨.duration (← rebalance n a d),.utc⟩
  TemporalFast.compute op first (.date a.date) other

inductive Calculated (first : Bool) (n : Int) (a : Civil) :
    TemporalInvalid.Op → Option Payload → ISO.Result → Prop where
  | date {op y v} : op ≠ .round → TemporalFast.Computed first (.date a.date) op y v →
      Calculated first n a op y v
  | duration {d e} : Balanced n a d e →
      Calculated first n a .round (some (.duration d)) (.value ⟨.duration e,.utc⟩)

variable {op : TemporalInvalid.Op} {n : Int} {a : Civil} {v : ISO.Result} {y : Option Payload} {q : Task}

theorem calculated {first} (h : result op first n a y = some v) :
    Calculated first n a op y v := by
  unfold result at h
  split at h
  · next he =>
    subst op
    split at h
    · obtain ⟨_,r,h⟩ := Exact.next h
      cases h
      exact .duration (balanced r)
    · cases h
  · exact .date (by assumption) (TemporalFast.computed h)

def attempt (op : TemporalInvalid.Op) (n : Int) (a : Civil) (q : Task) : Bool := Id.run do
  let some y := operand op q | return false
  let some v := result op q.first n a y | return false
  return v.valid

structure Good (op : TemporalInvalid.Op) (n : Int) (a : Civil) (q : Task) (y : Option Payload)
    (v : ISO.Result) : Prop where
  input : operand op q = some y
  output : Calculated q.first n a op y v
  valid : v.valid = true

theorem good (h : attempt op n a q = true) : ∃ y v, Good op n a q y v := by
  unfold attempt at h
  cases chosen : operand op q <;> rw [chosen] at h
  · cases h
  case some peer =>
    cases computed : result op q.first n a peer <;> simp only [computed] at h
    · cases h
    exact ⟨_,_,chosen,calculated computed,h⟩

structure Program where
  zoned : Input
  op : TemporalInvalid.Op
  tasks : List Task
  deriving Lean.ToExpr, Repr

def check (p : Program) : Bool := Id.run do
  let some (.zonedUTC n) := p.zoned.evaluate | return false
  let some a := Rounding.utc n | return false
  return (.date a.date : Payload).valid && !p.tasks.isEmpty &&
    p.tasks.all (attempt p.op n a)

structure Verified (p : Program) (n : Int) (a : Civil) : Prop where
  argument : p.zoned.evaluate = some (.zonedUTC n)
  zone : Rounding.utc n = some a
  atEpoch : a.epoch = n ∧ a.date.dateTime a.time = true
  day : (Payload.date a.date).valid = true
  nonempty : (!p.tasks.isEmpty) = true
  calls : p.tasks.all (attempt p.op n a) = true

theorem verified {p} (ok : check p = true) : ∃ n a, Verified p n a := by
  unfold check at ok
  cases src : p.zoned.evaluate <;> rw [src] at ok
  · cases ok
  case some z =>
    cases z <;> try cases ok
    case zonedUTC n =>
      cases pos : Rounding.utc n with
      | none => simp only [pos] at ok; cases ok
      | some a =>
        have valid := Rounding.utc_exact pos
        simp only [pos] at ok
        have fields := Bool.and_eq_true_iff.mp ok
        exact ⟨n,a,⟨src,pos,⟨valid.2,valid.1⟩,(Bool.and_eq_true_iff.mp fields.1).1,
          (Bool.and_eq_true_iff.mp fields.1).2,fields.2⟩⟩

end JsProof.Test262.TemporalZonePrototype
