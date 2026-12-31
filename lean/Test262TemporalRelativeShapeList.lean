import Test262TemporalRelativeShapeFields

/-!
Construct distinct nested bags for a series of ordinary calls. In a number loop, prove the length and indexed reads through exhaustion. Each primitive is rejected before any string conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeShape
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Atom Bag Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Home Operands Constructed Second)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

inductive Assertions (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (a : Action) (i j : ObjectId) : World S → List Bag → World S → Prop where
  | done {start} : Assertions strict r e fn a i j start [] start
  | more {start next u last id xs rest} :
      TemporalTypes.Made r start xs id next →
      Call strict r e fn a i j (ConversionError r xs) .type (.object id) next u →
      Assertions strict r e fn a i j u rest last → Assertions strict r e fn a i j start (xs::rest) last

theorem assertions {rows : List Bag} (strict : Bool) (h : Installed r e fn a w)
    (pair : Operands r w i j) (ok : a.checked = true) (all : rows.all incomplete = true) :
    ∃ z, Assertions strict r e fn a i j w rows z ∧ w.extendsHeap z := by
  induction rows generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons xs rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    obtain ⟨k,t,made,stored,wt⟩ := TemporalTypes.made r w xs
    have bad : ∀ v, t.extendsHeap v → ConversionError r xs v (.object k) .type := by
      intro v tv
      exact conversion (stored.preserved tv) (h.home.keep (World.append wt tv)).fields all.1
    obtain ⟨u,caught,tu⟩ := call (why := ConversionError r xs) strict (h.keep wt)
      (pair.more wt) ok .type bad
    have wu := World.append wt tu
    obtain ⟨z,tail,uz⟩ := ih (h.keep wu) (pair.more wu) all.2
    exact ⟨z,.more made caught tail,World.append wu uz⟩

inductive NonString (w : World S) : V → Fault → Prop where
  | number (n : Number) : NonString w (.primitive (.number n)) .type

def numeric : V → Bool
  | .primitive (.number _) => true
  | _ => false

def NumberLoop (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (a : Action) (i j : ObjectId) (w : World S) (vs : List V) (z : World S) :=
  ∃ k t, TemporalTypes.Literal r w vs k t ∧
    TemporalTypes.Walk (Call strict r e fn a i j NonString .type) k vs.length t 0 vs z

theorem numbers {vs : List V} (strict : Bool) (h : Installed r e fn a w)
    (pair : Operands r w i j) (ok : a.checked = true) (small : vs.length ≤ Arrays.maxLength)
    (good : vs.all numeric = true) :
    ∃ z, NumberLoop strict r e fn a i j w vs z ∧ w.extendsHeap z := by
  obtain ⟨k,t,made,available,wt⟩ := TemporalTypes.literal r w small
  let step := Call (S := S) strict r e fn a i j NonString .type
  have run : ∀ x v, t.extendsHeap v → numeric x = true → ∃ z, step x v z ∧ v.extendsHeap z := by
    intro x v tv number
    have wv := World.append wt tv
    apply call strict (h.keep wv) (pair.more wv) ok .type
    intro u _
    unfold numeric at number
    split at number
    · exact .number _
    · cases number
  obtain ⟨z,loop,tz⟩ := TemporalTypes.walk step numeric available run good
  exact ⟨z,⟨k,t,made,loop⟩,World.append wt tz⟩

end JsProof.Test262.TemporalRelativeShape
