import Test262DynamicArgumentSyntax
import ObjectIntegrityOrdinary
import ObjectRules

/-!
An existing own data descriptor is the only property assignment admitted. Perform [[Set]] even for a frozen object. The assignment expression still returns the right-hand value on a false result in sloppy code. A strict false result is a TypeError. Only ordinary successful expressions may proceed to import.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument
open Values
open Objects (Heap Object Descriptor Outcome Completion)
open Objects.Integrity (protect)

def noGetter : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)
def isolated (o : Object) : Heap Unit := ⟨[o],()⟩

def State.introOne (s : State) : Intro → Option State
  | .declare mutable_ x value => do
    guard ((s.find x).isNone)
    return s.rebind x ⟨mutable_,value⟩
  | .patch spec => some (patch s (some spec))
  | .freeze x => do
    let some ⟨w,.record o⟩ := s.find x | none
    return s.rebind x ⟨w,.record (protect .frozen o)⟩

def initial (ds : List Intro) : Option State := ds.foldlM State.introOne {}

theorem freeze_step {o : Object} (distinct : o.Unique) :
    Objects.Integrity.run Objects.Integrity.ordinary (isolated o) 0 (.set .frozen) =
      some (.normal true,isolated (protect .frozen o)) :=
  Objects.Integrity.run_set (o := o) rfl distinct .frozen

def readData (o : Object) (k : String) : Option Text := do
  let some (.data ..) := o.own (key k) | none
  let (.normal (.primitive (.text text)),_) ←
    Objects.get noGetter (isolated o) 0 (key k) (.object 0) 1 | none
  return text

def assignData (strict : Bool) (o : Object) (k : String) (value : Text) :
    Option (Outcome Unit Text) := do
  let some (.data ..) := o.own (key k) | none
  let (.normal wrote,h) ←
    Objects.set noGetter (isolated o) 0 (key k) (.primitive (.text value)) (.object 0) 1 | none
  return (if strict && !wrote then .typeError else .normal value,h)

theorem assigned {o : Object} {k : String} {old e c}
    (hit : o.own (key k) = some (.data old true e c)) (strict : Bool) (v : Text) :
    assignData strict o k v =
      some (.normal v,isolated (o.put (key k) (.data (.primitive (.text v)) true e c))) := by
  have step : Objects.Set noGetter (isolated o) 0 (key k) (.primitive (.text v)) (.object 0) 1
      (.normal true,isolated (o.put (key k) (.data (.primitive (.text v)) true e c))) :=
    ⟨_,.own rfl hit,.data (.replace rfl hit)⟩
  unfold assignData
  rw [hit,Objects.set_iff.mp step]
  cases strict <;> rfl

theorem frozen {o : Object} {k : String} {old w e c}
    (hit : o.own (key k) = some (.data old w e c)) (v : Text) :
    assignData false (protect .frozen o) k v = some (.normal v,isolated (protect .frozen o)) ∧
    assignData true (protect .frozen o) k v = some (.typeError,isolated (protect .frozen o)) := by
  have read : (protect .frozen o).own (key k) = some (.data old false e false) := by
    rw [Objects.Integrity.own,hit]
    rfl
  have step : Objects.Set noGetter (isolated (protect .frozen o)) 0 (key k)
      (.primitive (.text v)) (.object 0) 1 (.normal false,isolated (protect .frozen o)) :=
    ⟨_,.own rfl read,.readonly⟩
  unfold assignData
  rw [read,Objects.set_iff.mp step]
  exact ⟨rfl,rfl⟩

def Place.before (s : State) : Place → Option Text
  | .name x => s.text x
  | .property x k => do
    let some ⟨_,.record o⟩ := s.find x | none
    readData o k

def Place.write (s : State) (strict : Bool) (v : Text) : Place → Option State
  | .name x => do
    let some ⟨true,_⟩ := s.find x | none
    return s.rebind x ⟨true,.scalar (.text v)⟩
  | .property x k => do
    let some ⟨w,.record o⟩ := s.find x | none
    let (.normal _,h) ← assignData strict o k v | none
    let after ← h.node 0
    return s.rebind x ⟨w,.record after⟩

def Place.evaluate (s : State) (strict : Bool) (lhs : Place) (concat : Bool) (rhs : String) :
    Option (Text × State) := do
  let left ← if concat then lhs.before s else some []
  let right ← s.text rhs
  let value := left ++ right
  return (value,← lhs.write s strict value)

theorem updated {s : State} {x rhs : String} {old : Value} {result : Text}
    (slot : s.find x = some ⟨true,old⟩) (got : s.text rhs = some result) (strict : Bool) :
    ∃ t, Place.evaluate s strict (.name x) false rhs = some (result,t) ∧
      t.text x = some result ∧ (∀ y, y ≠ x → t.find y = s.find y) := by
  refine ⟨s.rebind x ⟨true,.scalar (.text result)⟩,?_,?_,fun _ h => s.elsewhere _ _ _ h⟩
  · unfold Place.evaluate
    rw [got]
    change ((Place.write s strict result (.name x)) >>= fun t => some (result,t)) = _
    rw [Place.write,slot]
    rfl
  · rw [State.text,State.deref,State.here]
    rfl

theorem appended {s : State} {x rhs : String} {first second : Text}
    (slot : s.find x = some ⟨true,.scalar (.text first)⟩)
    (got : s.text rhs = some second) (strict : Bool) :
    ∃ t, Place.evaluate s strict (.name x) true rhs = some (first ++ second,t) ∧
      t.text x = some (first ++ second) := by
  have before : s.text x = some first := by rw [State.text,State.deref,slot]; rfl
  refine ⟨s.rebind x ⟨true,.scalar (.text (first ++ second))⟩,?_,?_⟩
  · unfold Place.evaluate
    rw [got]
    have left : Place.before s (.name x) = some first := before
    rw [left]
    change ((Place.write s strict (first ++ second) (.name x)) >>= fun t => some (first ++ second,t)) = _
    rw [Place.write,slot]
    rfl
  · rw [State.text,State.deref,State.here]
    rfl

end JsProof.Test262.DynamicArgument
