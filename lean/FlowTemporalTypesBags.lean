import FlowTemporalTypesArguments

/-!
The arithmetic branch interprets the previously built field bag as a
duration. The calendar branch reads it in the order selected by the
method and stops on the first range error. For Duration.compare the
second conversion starts in the heap left by the first one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTypesComposition
open Objects Objects.Temporal TemporalWorld TemporalTypes
open TemporalInvalid (Site Realm Ready)
open GeneratorMeta (V key ascii)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u v z : World S}
  {r : TemporalInvalid.Realm} {s : Site} {e : TypeErrorInfo} {strict given : Bool}
  {p : TemporalTypes.Program} {x : V} {i j : ObjectId} {a : Attempt}
  {form : Form} {out : Stage} {args : List V} {xs ys : Bag}

open TemporalInvalidComposition (test_step)
variable {other : List V}

def bag (r : TemporalInvalid.Realm) (s : Site) (xs : Bag) (i : ObjectId) : Code S Stage :=
  if arithmetic s then
    seq (convertDuration r xs i (decide (s.op = .subtract))) (.done .proceed)
  else
    seq (ensure (decide (s.op = .fromString ∨ s.op = .withFields)))
      (seq (ensure (calendarOrTime s.family))
        (seq (ensure (represents xs (decide (s.op = .withFields)) s.family))
          (seq (TemporalFields.unbranded i)
            (TemporalFields.inspect i xs (order (decide (s.op = .withFields)) s.family)))))

theorem calendar_branch (ok : s.op = .fromString ∨ s.op = .withFields) :
    arithmetic s = false := by
  rcases ok with yes|yes <;> rw [arithmetic,yes] <;> exact Bool.and_false _

theorem bag_iff (made : Made r w xs i u) :
    Runs sys (bag r s xs i) u out v ↔ Operands r s w (.fields xs) [.object i] u out v := by
  constructor
  · intro run
    rw [bag] at run
    split at run
    next yes =>
      obtain ⟨_,convert,last⟩ := seq_iff.mp run
      cases last
      exact .amount yes made (convert_iff.mp convert)
    next =>
      rw [test_step,decide_eq_true_iff,test_step,test_step,seq_iff] at run
      obtain ⟨op,calendar,represented,_,check,fields⟩ := run
      obtain ⟨none,rfl⟩ := TemporalFields.unbranded_iff.mp check
      obtain ⟨seen,rfl⟩ := TemporalFields.inspect_iff.mp fields
      exact .calendar op calendar represented made none seen
  · intro run
    cases run with
    | amount yes _ convert =>
      rw [bag,ite_eq_left yes]
      exact seq_iff.mpr ⟨_,convert_iff.mpr convert,.done⟩
    | calendar op calendar represented _ none seen =>
      rw [bag,calendar_branch op,ite_eq_right (by decide : false ≠ true)]
      exact test_step.mpr ⟨decide_eq_true op,test_step.mpr ⟨calendar,test_step.mpr ⟨represented,
        seq_iff.mpr ⟨_,TemporalFields.unbranded_iff.mpr ⟨none,rfl⟩,
          TemporalFields.inspect_iff.mpr ⟨seen,rfl⟩⟩⟩⟩⟩

def pair (r : TemporalInvalid.Realm) (s : Site) (xs ys : Bag) (i j : ObjectId) : Code S Stage :=
  seq (ensure (decide (s.op = .compare ∧ s.family = .duration)))
    (seq (convertDuration r xs i false)
      (seq (convertDuration r ys j false) (.done .proceed)))

theorem pair_iff (left : Made r w xs i t) (right : Made r t ys j u) :
    Runs sys (pair r s xs ys i j) u out v ↔
      Operands r s w (.pair xs ys) [.object i,.object j] u out v := by
  rw [pair,test_step,decide_eq_true_iff,seq_iff]
  constructor
  · rintro ⟨⟨op,kind⟩,_,first,last⟩
    obtain ⟨_,second,done⟩ := seq_iff.mp last
    cases done
    exact .compare op kind left right (convert_iff.mp first) (convert_iff.mp second)
  · intro ran
    cases ran with
    | compare op kind _ _ first second =>
      exact ⟨⟨op,kind⟩,_,convert_iff.mpr first,seq_iff.mpr ⟨_,convert_iff.mpr second,.done⟩⟩

end JsProof.Test262.TemporalTypesComposition
