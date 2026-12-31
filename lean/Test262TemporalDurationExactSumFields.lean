import Test262TemporalDurationExcessCall
import Test262JSONDecimal
import Test262BinaryBig

/-!
Numeric fields include unary signs, MAX_SAFE_INTEGER and finite binary64 addition. Check all operands and the rounded sum before constructing a duration-like record.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExactSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Literal)
open TemporalDurationExcess (Env Context action signs)
open TemporalInvalid (Realm Live MemberLookup Enters)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (Resolved resolved)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Resolution (Captured Saved field save)
open Objects.Temporal.SubsecondShift (maximum)
open BinaryScript (Big.run)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId} {e : Env}
  {sub strict : Bool} {a b c d : Duration} {r : Realm}

inductive Base where
  | number (n : Int)
  | maxSafe
  deriving Lean.ToExpr

def Base.numberValue : Base → Int
  | .number n => n
  | .maxSafe => maximum

inductive Expression where
  | simple (base : Base)
  | add (base : Base) (offset : Int)
  deriving Lean.ToExpr

def value : Expression → Int
  | .simple base => base.numberValue
  | .add base y => base.numberValue + y

def precise (n : Int) := decide (field n = some n)

def exact : Expression → Bool
  | .simple base => precise base.numberValue
  | .add base y =>
    let x := base.numberValue
    precise x && precise y && precise (x+y) &&
      decide (JSONDecimal.add (.ofInt x) (.ofInt y) = some (.ofInt (x+y)))

def NumberRead (e : Env) (w : World S) :=
  IntrinsicOwn.Reads w.heap e.number (key "MAX_SAFE_INTEGER") (TemporalSubsecondShift.safeValue false)

structure Evaluated (e : Env) (w : World S) (x : Expression) : Prop where
  property : NumberRead e w
  stored : (Literal.integer (value x)).Exact
  addition : ∀ base offset, x = .add base offset →
    let n := base.numberValue
    (Literal.integer n).Exact ∧ (Literal.integer offset).Exact ∧
    JSONDecimal.Adds (.ofInt n) (.ofInt offset) (.ofInt (n+offset))

theorem exactInt {n} (ok : precise n = true) : (Literal.integer n).Exact :=
  Objects.Temporal.SubsecondShift.signedUnits (Objects.Temporal.Resolution.captured (of_decide_eq_true ok))

theorem evaluated {x} (h : Context e sub w) (ok : exact x = true) : Evaluated e w x := by
  cases x with
  | simple base => exact ⟨h.max.read,exactInt ok,by intros; contradiction⟩
  | add base offset =>
    simp only [exact,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨h.max.read,exactInt ok.1.2,?_⟩
    rintro _ _ eq
    cases eq
    exact ⟨exactInt ok.1.1.1,exactInt ok.1.1.2,JSONDecimal.add_iff.mp ok.2⟩

abbrev Record := List (Part × Expression)

def fields (xs : Record) : Bag := xs.map fun (k,x) => (k,.int (value x))
def actual (xs : Record) := duration (fields xs)

def usable (xs : Record) :=
  xs.all (fun item => exact item.2) && TemporalTypes.validDuration (fields xs) false &&
    decide (save (actual xs) = some (actual xs))

variable {xs : Record}

structure Usable (e : Env) (w : World S) (xs : Record) : Prop where
  arguments : ∀ k x, (k,x) ∈ xs → Evaluated e w x
  bag : TemporalTypes.validDuration (fields xs) false = true
  valid : Saved (actual xs) (actual xs)

theorem checkedEntry {α : Type} {xs : List α} {p : α → Bool}
    (ok : xs.all p = true) {x : α} (mem : x ∈ xs) : p x = true := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases mem with
    | head => exact ok.1
    | tail _ rest => exact ih ok.2 rest

theorem usableFields (h : Context e sub w) (ok : usable xs = true) : Usable e w xs := by
  rw [usable,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨fun k x mem => evaluated h (checkedEntry ok.1.1 mem),ok.1.2,Resolution.saved ok.2⟩

end JsProof.Test262.TemporalDurationExactSum
