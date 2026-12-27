import ObjectStringSubstrNumeric
import NumberOrder

/-! The built-in and reference calls on primitive inputs. Invert the
respective position plans independently, then use the computed bounds
to discharge the reference and its per-unit assertion loop. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Strings.Substr.Reference
open Values (Text Number)
open ArraySearch (truncate)
variable {S : Type}

def target (s : Text) := Value.primitive (.text s)
def num (x : Number) := Value.primitive (.number x)

def lengthArg : Option Number → Value
  | none => .undef
  | some y => num y

def actual (s : Text) (x : Number) (y : Option Number) :=
  answer s (truncate x) (y.map truncate)

def low (s : Text) (x : Number) := signedStart s.length x
def high (s : Text) (x : Number) (y : Option Number) :=
  Number.ofNat (stop s.length (integer x).1 (y.map (fun n => (integer n).1)))

def expected (s : Text) (x : Number) (y : Option Number) :=
  Segment.substring.answer s (truncate (low s x)) (some (truncate (high s x y)))

theorem expected_eq (s : Text) (x : Number) (y : Option Number) (bound : s.length ≤ limit) :
    expected s x y = actual s x y := by
  have upper := (bounds s.length (integer x).1 (y.map (fun n => (integer n).1))).2.2.2
  have highBound := exact_small _ (Nat.le_trans upper bound)
  have args : y.map (fun n => (integer n).1) = y.map truncate := by
    cases y with
    | none => rfl
    | some b => exact congrArg some (integer_index b)
  rw [expected,low,offset _ _ bound,high,ArraySearch.trunc_nat highBound.1,args,
    integer_index,start_eq,stop_eq]
  exact reference s _ _

theorem text (ops : Ops S) (h : Heap S) (ok : Text.Representable s) :
    toText ops h (target s) = some (.normal s,h) := by
  have asText : ops.codec.asText (target s) = some (.normal s) := by
    change (if allowed s then some (Completion.normal s) else none) = _
    rw [ite_eq_left (allowed_iff.mpr ok)]
  change (ops.codec.asText (target s)).map (fun c => (c,h)) = _
  rw [asText]
  rfl

theorem builtin (ops : Ops S) (h : Heap S) (ok : Text.Representable s)
    (x : Number) (y : Option Number) :
    ∃ es, Executes ops h (plan (target s) [num x,lengthArg y])
      ⟨.normal (.text (actual s x y)),h,es⟩ := by
  cases y with
  | none =>
    exact ⟨_,run_iff.mp (normal_iff.mpr ⟨rfl,s,h,x,h,none,[],text ops h ok,rfl,
      .implicit,rfl,rfl⟩)⟩
  | some y =>
    have last : Length ops h (some (num y)) (some (truncate y)) h [.number (num y) (.normal y)] :=
      .explicit (b := y) rfl
    exact ⟨_,run_iff.mp (normal_iff.mpr ⟨rfl,s,h,x,h,_,_,text ops h ok,rfl,last,rfl,rfl⟩)⟩

theorem baseline (ops : Ops S) (h : Heap S) (ok : Text.Representable s)
    (x : Number) (y : Option Number) :
    ∃ es, Executes ops h ((Position.span .substring).plan (target s)
        [num (low s x),num (high s x y)]) ⟨.normal (.text (expected s x y)),h,es⟩ := by
  have endValue : endArg [num (low s x),num (high s x y)] = some (num (high s x y)) := rfl
  exact ⟨_,run_iff.mp ((span_iff .substring (target s) endValue).mpr
    ⟨rfl,s,h,low s x,h,high s x y,text ops h ok,rfl,rfl,rfl,rfl⟩)⟩

def UnitLoop (s : Text) (a : Nat) (result : Text) :=
  (∀ j, j ≤ result.length →
    (Number.ofNat j).lt (.ofNat result.length) = decide (j < result.length)) ∧
  ∀ j, j < result.length → Exact (j+1) ∧ Exact (a+j) ∧
    ∃ unit, Text.unitAt result j = some unit ∧ Text.unitAt s (a+j) = some unit

theorem loop (s : Text) (i : Offset) (n : Option Offset) (bound : s.length ≤ limit) :
    UnitLoop s (first s.length i) (answer s i n) := by
  have le : (answer s i n).length ≤ limit := by
    rw [length]
    exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_trans (amount_le ..) bound)
  constructor
  · intro j atMost
    exact Number.natural_lt (exact_small _ (Nat.le_trans atMost le)).1 (exact_small _ le).1
  · intro j inside
    obtain ⟨index,unit⟩ := units inside
    exact ⟨exact_small _ (Nat.le_trans inside le),
      exact_small _ (Nat.le_trans (Nat.le_of_lt index) bound),_,Text.unitAt_get inside,
      (Text.unitAt_get index).trans (congrArg some unit.symm)⟩

def Checks (s : Text) (x : Number) (y : Option Number) :=
  let a := (integer x).1
  let b := y.map (fun n => (integer n).1)
  let l := start s.length a
  let d := count s.length b
  let e := stop s.length a b
  let r := expected s x y
  l ≤ s.length ∧ d ≤ s.length ∧ l ≤ e ∧ e ≤ s.length ∧ Exact (l + d) ∧
    Exact (e - l) ∧ r.length = e-l ∧ UnitLoop s l r ∧ actual s x y = r

theorem checks (s : Text) (x : Number) (y : Option Number) (bound : s.length ≤ limit) :
    Checks s x y := by
  have args : y.map (fun n => (integer n).1) = y.map truncate := by
    cases y with
    | none => rfl
    | some b => exact congrArg some (integer_index b)
  dsimp only [Checks]
  rw [expected_eq _ _ _ bound,args,integer_index]
  obtain ⟨a,b,c,d⟩ := bounds s.length (truncate x) (y.map truncate)
  refine ⟨a,b,c,d,exact_add _ _ (Nat.le_trans a bound) (Nat.le_trans b bound),
    exact_small _ (Nat.le_trans (Nat.sub_le ..) (Nat.le_trans d bound)),?_,?_,rfl⟩
  · rw [start_eq,stop_eq]
    exact Span.length (valid ..)
  · rw [start_eq]
    exact loop _ _ _ bound

end JsProof.Objects.Strings.Substr.Reference
