import Test262RelationRhsRead
import Test262RelationRhsShift
import Test262RelationBrandClass
import Test262RelationOrderTerms

/-!
Default field installation precedes the explicit constructor's try block. A failing GetValue wins over any later RHS-type check. A normal primitive result fails before lexical private-name resolution. Both failures pass through the catch parameter to an actual constructor lookup on a fresh error object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationRhs
open Values (Text Datum Number)
open Objects
open RelationOrder (V key)

open RelationBrand (deny)

def start : Option (ObjectId × ObjectId × Classes.Store) := do
  let (.normal (),layout) ← Classes.declare deny Classes.empty
    ⟨"C",none,[⟨false,RelationBrand.hidden .field⟩]⟩ | none
  let cls ← Classes.lookup "C" layout.extra.classes
  let (.normal self,h) ← Classes.construct deny layout "C" | none
  guard (Classes.findSlot h ⟨self,cls.ctor,"field"⟩ = some (.field .undef))
  pure (self,cls.ctor,h)

theorem prepared :
    ∃ self owner h, start = some (self,owner,h) ∧
      Classes.findSlot h ⟨self,owner,"field"⟩ = some (.field .undef) := by
  -- A concrete witness is safe here because both equations are kernel-checked.
  let witness := start.getD (0,0,Classes.empty)
  exact ⟨witness.1,witness.2.1,witness.2.2,rfl,rfl⟩

inductive Input where
  | abrupt (error : Fault)
  | value (v : V)

inductive Answer where
  | abrupt (error : Fault)
  | normal (b : Bool)

def operand : Operand → Option Input
  | .missing id => if unbound id then some (.abrupt .reference) else none
  | .shiftObject n => do pure (.value (.primitive (.number (← shift (Number.ofNat n)))))

def apply (h : Classes.Store) (owner : ObjectId) : Input → Option Answer
  | .abrupt fault => some (.abrupt fault)
  | .value (.object id) => do
    let gate := RelationBrand.Gate.hidden .field [RelationBrand.frame .field owner]
    pure (.normal (← RelationBrand.membership h id gate))
  | .value _ => some (.abrupt .type)

def evaluate (h : Classes.Store) (owner : ObjectId) (op : Operand) :=
  (operand op).bind (apply h owner)

theorem shift_throws (h : Classes.Store) (owner n) :
    evaluate h owner (.shiftObject n) = some (.abrupt .type) := by
  rw [evaluate,operand,always_zero]; rfl

theorem unresolved (h : Classes.Store) (owner) {id}
    (absent : unbound id = true) :
    evaluate h owner (.missing id) = some (.abrupt .reference) := by
  rw [evaluate,operand,ite_eq_left absent]; rfl

def prototype : Fault → ObjectId
  | .type => 16
  | .reference => 17

def constructor : Fault → ObjectId
  | .type => 7
  | .reference => 8

def observe (actual expected : Fault) : Bool :=
  let (r,h) := RelationOrder.throwing (RelationOrder.initial false) (prototype actual)
  match r with
  | .throwValue (.object i) =>
    match RelationOrder.read h i (key "constructor") with
    | some (.normal (.object id),_) => id == constructor expected
    | _ => false
  | _ => false

theorem exact_error (actual expected : Fault) :
    observe actual expected = true ↔ actual = expected := by
  cases actual <;> cases expected <;> decide

def check (p : Program) : Bool :=
  match start with
  | some (_,owner,h) =>
    match evaluate h owner p.operand with
    | some (.abrupt e) => observe e p.expected
    | _ => false
  | _ => false

def Effects (p : Program) :=
  ∃ self owner h, start = some (self,owner,h) ∧
    Classes.findSlot h ⟨self,owner,"field"⟩ = some (.field .undef) ∧
    evaluate h owner p.operand = some (.abrupt p.expected) ∧ observe p.expected p.expected = true

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    obtain ⟨self,owner,h,ready,slot⟩ := prepared
    rw [check,ready] at ok
    dsimp only at ok
    cases result : evaluate h owner p.operand with
    | none => rw [result] at ok; cases ok
    | some r =>
      rw [result] at ok
      cases r with
      | normal => cases ok
      | abrupt e =>
        have same := (exact_error e p.expected).mp ok
        subst e
        exact ⟨_,_,_,ready,slot,result,ok⟩
  · rintro ⟨self,owner,h,ready,_,result,observed⟩
    simp only [check,ready,result]
    exact observed

end JsProof.Test262.RelationRhs
