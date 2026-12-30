import Test262TemporalRoundUnitsCall
import Test262TemporalTypesArray

/-!
The two calls return distinct objects with equal payloads.
Each callback receives the current unit from the same dense array,
and the first result stays live after the second call.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundUnits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)

inductive Style where
  | plural (short : Bool)
  | compare (shortFirst : Bool)
  deriving Lean.ToExpr

def Style.first : Style → Bool
  | .plural short => short
  | .compare shortFirst => shortFirst

def Style.second : Style → Bool
  | .plural short => short
  | .compare shortFirst => !shortFirst

def Style.other (x : Text) : Style → Text
  | .plural _ => x ++ [115]
  | .compare _ => x

def Comparison (strict : Bool) (r : Realm) (fn : ObjectId) (p : Point) (i : ObjectId)
    (s : Style) (x : Text) (w z : World S) :=
  (∃ u, x = singular u) ∧ Bound strict "smallestUnit" (.primitive (.text x)) ∧
  ∃ y j t k, Call strict r fn p i s.first x w y j t ∧
    Call strict r fn p i s.second (s.other x) t y k z ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    Held r z ⟨y,p.offset⟩ j ∧ Held r z ⟨y,p.offset⟩ k

variable {S : Type} {r : Realm} {p : Point} {i j k fn : ObjectId} {x : Text}
  {w t z : World S} {y : Payload} {strict : Bool} {u : Measure}
variable {s : Style} {xs : List Text}

theorem compare (strict : Bool) (s : Style) (ctx : Context r fn p i w)
    (ok : (run p x).isSome = true) :
    ∃ z, Comparison strict r fn p i s x w z ∧ w.extendsHeap z := by
  obtain ⟨y,name,unit,pluralValue⟩ := both ok
  have other : Answer p (s.other x) y := by
    cases s with
    | compare => exact unit
    | plural => exact pluralValue
  obtain ⟨j,t,left,wt⟩ := call strict s.first ctx unit
  obtain ⟨k,z,right,tz⟩ := call strict s.second (ctx.keep wt) other
  exact ⟨z,⟨name,bound _ _ _,y,j,t,k,left,right,left.fresh ctx.input,right.fresh (ctx.input.more wt),
    right.fresh left.result,left.result.more tz,right.result⟩,World.append wt tz⟩

def unit (x : Text) : V := .primitive (.text x)
def checks (p : Point) (xs : List Text) := xs.all fun x => (run p x).isSome

inductive Loop (strict : Bool) (r : Realm) (fn : ObjectId) (p : Point) (i : ObjectId)
    (s : Style) (a n : Nat) : Nat → List Text → World S → World S → Prop where
  | done {h : World S} : Loop strict r fn p i s a n n [] h h
  | next {off : Nat} {name : Text} {ys : List Text} {h v u : World S} :
      off < n → IntrinsicOwn.Reads h.heap a (Assign.indexKey off) (unit name) →
      Comparison strict r fn p i s name h v →
      Loop strict r fn p i s a n (off+1) ys v u →
      Loop strict r fn p i s a n off (name::ys) h u

theorem loop (strict : Bool) (s : Style) {a n off} (ctx : Context r fn p i w)
    (data : TemporalTypes.Available w a n off (xs.map unit)) (ok : checks p xs = true) :
    ∃ z, Loop strict r fn p i s a n off xs w z ∧ w.extendsHeap z := by
  induction xs generalizing w off with
  | nil =>
    have eq : off = n := data.1
    rw [eq]
    exact ⟨_,.done,World.unchanged _⟩
  | cons x xs ih =>
    obtain ⟨_,get⟩ := data.2 _ (World.unchanged _)
    have lt : off < n := by
      have size : off + ((xs.map unit).length+1) = n := data.1
      rw [← size,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    rw [checks,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨t,seen,wt⟩ := compare strict s ctx ok.1
    obtain ⟨z,tail,tz⟩ := ih (ctx.keep wt) (data.next wt) ok.2
    exact ⟨_,.next lt (get 0 _ rfl) seen tail,World.append wt tz⟩

end JsProof.Test262.TemporalRoundUnits
