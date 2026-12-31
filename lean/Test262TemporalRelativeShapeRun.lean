import Test262TemporalRelativeShapeRead

/-!
Execute the entire program in an arbitrary installed realm. In the numeric loop every parsed integer must have its exact binary64 value. Both forms require at least one executed assertion.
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
variable {p : Program}

def Source.Runs (source : Source) (strict : Bool) (r : Realm) (e : TypeErrorInfo)
    (fn : ObjectId) (a : Action) (i j : ObjectId) (w z : World S) :=
  match source with
  | .bags rows => rows.isEmpty = false ∧ Assertions strict r e fn a i j w rows z
  | .loop ns => ns.isEmpty = false ∧ (∀ n ∈ ns, (Literal.integer n).Exact) ∧
      NumberLoop strict r e fn a i j w (values ns) z

theorem allNumbers (ns : List Int) : (values ns).all numeric = true := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact ih

theorem precise {ns : List Int} (h : (ns.all fun n => (Literal.integer n).safe) = true) :
    ∀ n ∈ ns, (Literal.integer n).Exact := by
  induction ns with
  | nil => intro n hn; cases hn
  | cons n rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    intro x hx
    cases hx with
    | head => exact Literal.exact_value h.1
    | tail _ later => exact ih h.2 _ later

theorem run {source : Source} (strict : Bool) (h : Installed r e fn a w)
    (pair : Operands r w i j) (ok : a.checked = true) (valid : source.valid = true) :
    ∃ z, source.Runs strict r e fn a i j w z ∧ w.extendsHeap z := by
  cases source with
  | bags rows =>
    rw [Source.valid,Bool.and_eq_true,Bool.not_eq_true'] at valid
    obtain ⟨z,each,wz⟩ := assertions strict h pair ok valid.2
    exact ⟨z,⟨valid.1,each⟩,wz⟩
  | loop ns =>
    rw [Source.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at valid
    have small : (values ns).length ≤ Arrays.maxLength := by
      rw [values,List.length_map]
      exact valid.1.2
    have exactValues : ∀ n ∈ ns, (Literal.integer n).Exact :=
      precise valid.2
    obtain ⟨z,each,wz⟩ := numbers strict h pair ok small (allNumbers ns)
    exact ⟨z,⟨valid.1.1,exactValues,each⟩,wz⟩

def Executed (strict : Bool) (p : Program) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (w z : World S) :=
  ∃ i j t, Bound strict r p.first p.second i j w t ∧
    p.source.Runs strict r e fn p.action i j t z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (w : World S),
    Installed r e fn p.action w → ∃ z, Executed strict p r e fn w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r e fn w live
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨one,two⟩,action⟩,rest⟩ := ok
  obtain ⟨i,j,t,bound⟩ := bindPair strict live one two
  obtain ⟨z,each,tz⟩ := run strict (live.keep bound.preserve) bound.present action rest
  exact ⟨z,i,j,t,bound,each,World.append bound.preserve tz⟩

end JsProof.Test262.TemporalRelativeShape
