import Test262TemporalYearTable
import ObjectCountedLoopRun

/-!
The body first constructs the receiver, then evaluates the getter and
the expected expression, in argument order. The successful SameValue
comparison leaves the receiver and all earlier objects in the heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalYear
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (key)
open Values (Number)
variable {S : Type} {w t : World S} {r : Realm} {p : Program} {y : Nat}
  {ref : Option ObjectId}

def Same : Objects.Value → Objects.Value → Prop
  | .primitive (.number x),.primitive (.number y) => x.sameValue y = true
  | .primitive (.flag x),.primitive (.flag y) => x = y
  | _,_ => False

theorem same (a : Answer) : Same (value a) (value a) := by
  cases a with
  | flag b => exact rfl
  | num n => exact (Number.sameValue_iff ..).mpr rfl

def Program.test (p : Program) (y : Nat) :=
  p.calendar.valid p.kind y &&
    decide (CalendarYear.read p.calendar y p.property = p.expected.eval y)

def Invariant (r : Realm) (p : Program) (ref : Option ObjectId) (w : World S) :=
  Live r p w ∧ Ready r w p.expected.table ref

def Body (strict : Bool) (r : Realm) (p : Program) (ref : Option ObjectId)
    (y : Nat) (w t : World S) : Prop :=
  ∃ i a b, Construct strict r p y w i t ∧ TemporalBuiltin.Bound strict "date" i ∧
    ReadResult r p t i a ∧ Evaluated r t ref y p.expected b ∧
    Same (value a) (value b) ∧ w.extendsHeap t

theorem closed (strict : Bool) (r : Realm) (ref : Option ObjectId) (ok : p.expected.safe = true) :
    CountedLoop.Closed (S:=World S) (Invariant r p ref) p.test (Body strict r p ref) := by
  rintro y w fit good ⟨live,here⟩
  rw [Program.test,Bool.and_eq_true,decide_eq_true_eq] at good
  have small := Nat.le_trans (Nat.le_succ y) fit
  obtain ⟨i,t,created⟩ := construct strict live small good.1
  have ex := created.preserved
  have post := live.keep ex
  have kept := here.keep ex
  refine ⟨t,⟨i,_,_,created,TemporalBuiltin.bound _ _ _,read_result live created,
    evaluate post kept ok small,?_,ex⟩,post,kept⟩
  rw [good.2]; exact same _

def valid (p : Program) :=
  p.known && (p.expected.safe &&
    decide (p.start < p.stop ∧ p.stop ≤ 10000 ∧ p.stop - p.start ≤ 128))

def check (p : Program) :=
  valid p && CountedLoop.checks p.test p.start (p.stop - p.start)

theorem all_years : check p = true ↔
    valid p = true ∧ ∀ y, p.start ≤ y → y < p.stop →
      p.calendar.valid p.kind y = true ∧
      CalendarYear.read p.calendar y p.property = p.expected.eval y := by
  rw [check,Bool.and_eq_true,CountedLoop.checks_iff]
  have finish (ok : valid p = true) : p.start + (p.stop - p.start) = p.stop := by
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact Nat.add_sub_of_le (Nat.le_of_lt ok.2.2.1)
  constructor
  · rintro ⟨ok,all⟩
    rw [finish ok] at all
    refine ⟨ok,?_⟩
    intro y low high
    have h := all y low high
    rw [Program.test,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h
  · rintro ⟨ok,all⟩
    refine ⟨ok,?_⟩
    rw [finish ok]
    intro y low high
    rw [Program.test,Bool.and_eq_true,decide_eq_true_eq]
    exact all y low high

theorem preserved {strict : Bool} {i a b}
    (steps : CountedLoop.Runs strict (key "year") p.stop (Body strict r p ref) i a w b t) :
    w.extendsHeap t := by
  induction steps with
  | stop => exact World.unchanged _
  | more _ _ body _ _ _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,ext⟩ := body
    exact World.append ext ih

end JsProof.Test262.TemporalYear
