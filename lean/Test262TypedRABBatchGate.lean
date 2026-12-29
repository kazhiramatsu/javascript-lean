import Test262TypedRABBatchSyntax
import Test262TypedRABFillEffect

/-!
The selected view is validated anew at method entry. An empty
view is distinct from an out-of-bounds one, even for a no-op.
The helper's BigInt conversion precedes method validation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorStable (Mutation Setup setCell)
open IteratorRegrow (Views)
open IteratorResizeEdit (Mode Context Job)
open KeyedTable.Read (Reader take)
open ForOf.Resize (scalar conversion load)

open TypedArrays.Ranges (Request Plan prepare Runs)
open TypedArrayFamily (projection address inherited)
open TypedArrayBrands (Entry resolve)
open TypedRange (operations ordinary start)

def cast (big : Bool) : Job → Bool
  | .fill x _ => if big then decide (BigIntConversion.number (.ofNat x) = .value x) else true
  | _ => true

def Argument (e : Element) : Job → Prop
  | .fill n _ =>
    (∀ derived, TypedRABFill.bigBranch e derived = some (format e).big) ∧
    ((format e).big = true → BigIntConversion.Called (num n) (.value n))
  | _ => True

theorem argument {e : Element} {job : Job} (ready : cast (format e).big job = true) :
    Argument e job := by
  cases job with
  | fill n args =>
    refine ⟨TypedRABFill.branch e,fun big => ?_⟩
    rw [cast,ite_eq_left big] at ready
    exact .whole (BigIntConversion.exact_iff.mp (of_decide_eq_true ready))
  | _ => trivial

def property : Job → String
  | .copy .. => "copyWithin"
  | .fill .. => "fill"
  | .reverse => "reverse"

def entry : Job → Entry
  | .copy .. => TypedRange.method
  | .fill .. => TypedRange.filler
  | .reverse => ⟨22,.prototype,"reverse",0,.validate⟩

def Selected (e : Element) (j : Job) :=
  let h := projection e .prototype (.named (property j))
  let k := TypedArrayProperties.propertyKey (.named (property j))
  resolve .prototype (property j) = some (entry j) ∧
    (entry j).route = .validate ∧ ∀ fn : Calls Unit,
      Get fn h (address .prototype e) k (.object owner) 2 (.normal (.object (entry j).id),h)

theorem selected (e : Element) (j : Job) : Selected e j := by
  have key : resolve .prototype (property j) = some (entry j) := by cases j <;> rfl
  obtain ⟨missing,descriptor⟩ := TypedArrayStates.method_link key
  exact ⟨key,by cases j <;> rfl,fun _ => ⟨_,inherited missing descriptor e,.data⟩⟩

def validate (r : Region) (e : Element) (b : Block) :=
  TypedArrays.validate
    (fun i => if i = owner then some (r.view e) else none)
    (fun i => if i = 0 then .live b.size else .detached) (.object owner)

variable {r : Region} {s : Buffer} {b : Block} {e : Element} {le : Bool} {n : Nat}

theorem check (r : Region) (e : Element) (b : Block) :
    validate r e b =
      if (r.record e b).outOfBounds then .typeError else .normal (r.record e b) := by
  unfold validate
  exact TypedArrays.read_present (v:=r.view e) rfl _

theorem rejected (image : Image e le s b) (invalid : r.length s.size = none) :
    validate r e b = .typeError := by
  have bad : (r.record e b).outOfBounds = true := by
    cases h : (r.record e b).outOfBounds with
    | false =>
      have fits := (IteratorResize.bounds image).mp h
      rw [Region.length,ite_eq_left fits] at invalid
      cases invalid
    | true => rfl
  rw [check,ite_eq_left bad]

theorem validated (image : Image e le s b) (valid : r.length s.size = some n) :
    validate r e b = .normal (r.record e b) ∧ (r.record e b).length = some n := by
  refine ⟨?_,(IteratorResize.measured image).trans valid⟩
  have fits : r.endPos ≤ s.size := by
    unfold Region.length at valid
    split at valid
    · assumption
    · cases valid
  rw [check,(IteratorResize.bounds image).mpr fits]
  rfl

def capture (big : Bool) (n : Nat) (q : Request) :=
  prepare (operations (fun _ => some n) ordinary big) start q

def Captured (r : Region) (e : Element) (b : Block) (q : Request) (p : Plan) :=
  ∃ t, Runs (operations (fun _ => (r.record e b).length) ordinary (format e).big)
    start q (.normal p,t)

theorem captured {q : Request} {p : Plan} {t : TypedRange.Memory}
    (size : (r.record e b).length = some n)
    (done : capture (format e).big n q = some (.normal p,t)) :
    Captured r e b q p := by
  refine ⟨t,?_⟩
  rw [size]
  exact TypedArrays.Ranges.runs_iff.mp done
end JsProof.Test262.TypedRABBatch
