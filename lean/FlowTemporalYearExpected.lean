import FlowTemporalYearSearch

/-!
Expose the search result separately from the selected answer. Requiring
the same choice across callbacks prevents an equal pair of numeric arms
from hiding a change of branch. Only the selected numeric arm is evaluated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalYearComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalWorld
open TemporalYear
open GeneratorMeta (key str V ascii)
open Flow (Runs)
open TopLevel (Env)
variable {S : Type} {sys : Machine S} {w t u : World S} {o : Object}
  {p : TemporalYear.Program} {r : TemporalYear.Realm} {strict era : Bool}
  {ref : Option ObjectId} {y i j n : Nat} {a b : CalendarYear.Answer}
  {e f : Env}

variable {xs : List Nat} {a₁ a₂ : Nat} {expr : TemporalYear.Expression}
  {choice : Option Bool} {call : Calls S}

def numeral (n : Nat) (choice : Option Bool) : Code S (CalendarYear.Answer × Option Bool) :=
  seq (ensure (decide (n ≤ 2^53))) (.done (.num n,choice))

theorem numeral_iff {picked : Option Bool} :
    Trace (numeral n picked) w (a,choice) t ↔
      n ≤ 2^53 ∧ a = .num n ∧ choice = picked ∧ w = t := by
  rw [trace_iff,numeral,seq_iff]
  constructor
  · rintro ⟨_,check,done⟩
    obtain ⟨ok,rfl⟩ := ensure_iff.mp check
    cases done
    exact ⟨of_decide_eq_true ok,rfl,rfl,rfl⟩
  · rintro ⟨ok,rfl,rfl,rfl⟩
    exact ⟨_,ensure_iff.mpr ⟨decide_eq_true ok,rfl⟩,.done⟩

def expected (r : TemporalYear.Realm) (call : Calls S) (ref : Option ObjectId) (y : Nat) :
    TemporalYear.Expression → Code S (CalendarYear.Answer × Option Bool)
  | .literal n => numeral n none
  | .includes xs =>
    (search r call ref xs y).bind fun b => .done (.flag b,some b)
  | .branch xs u v =>
    (search r call ref xs y).bind fun b => numeral (if b then u else v) (some b)

theorem conditional :
    Trace (expected r call ref y (.branch xs a₁ a₂)) w (a,choice) w ↔
      ∃ hit, choice = some hit ∧ Trace (search r call ref xs y) w hit w ∧
        (if hit then a₁ else a₂) ≤ 2^53 ∧ a = .num (if hit then a₁ else a₂) := by
  rw [expected,bind_iff]
  constructor
  · rintro ⟨hit,_,ran,num⟩
    obtain ⟨ok,answer,chosen,rfl⟩ := numeral_iff.mp num
    exact ⟨hit,chosen,ran,ok,answer⟩
  · rintro ⟨hit,chosen,ran,ok,answer⟩
    exact ⟨hit,w,ran,numeral_iff.mpr ⟨ok,answer,chosen,rfl⟩⟩

theorem inclusion :
    Trace (expected r call ref y (.includes xs)) w (a,choice) w ↔
      ∃ hit, choice = some hit ∧ Trace (search r call ref xs y) w hit w ∧ a = .flag hit := by
  rw [expected,bind_iff]
  constructor
  · rintro ⟨hit,_,ran,last⟩
    cases trace_iff.mp last
    exact ⟨hit,rfl,ran,rfl⟩
  · rintro ⟨hit,rfl,ran,rfl⟩
    exact ⟨hit,w,ran,trace_iff.mpr .done⟩

def Predicts (r : TemporalYear.Realm) (w : World S) (ref : Option ObjectId) (y : Nat)
    (expr : TemporalYear.Expression) (a : CalendarYear.Answer) : Prop :=
  ∃ choice, ∀ call, Trace (expected r call ref y expr) w (a,choice) w

theorem expected_iff : Predicts r w ref y expr a ↔ Evaluated r w ref y expr a := by
  constructor
  · rintro ⟨choice,all⟩
    cases expr with
    | literal n =>
      obtain ⟨small,rfl,_,_⟩ := numeral_iff.mp (all refuse)
      exact .literal small
    | includes xs =>
      obtain ⟨b,eq,_,rfl⟩ := inclusion.mp (all refuse)
      apply Evaluated.includes
      apply search_iff.mp
      intro call
      obtain ⟨_,same,seen,_⟩ := inclusion.mp (all call)
      cases eq.symm.trans same
      exact seen
    | branch xs u v =>
      obtain ⟨b,eq,_,small,rfl⟩ := conditional.mp (all refuse)
      have checked : TemporalYear.Search r w ref xs y b := by
        apply search_iff.mp
        intro call
        obtain ⟨_,same,seen,_⟩ := conditional.mp (all call)
        cases eq.symm.trans same
        exact seen
      cases b with
      | false => exact .no checked small
      | true => exact .yes checked small
  · intro ok
    cases ok with
    | literal small => exact ⟨none,fun _ => numeral_iff.mpr ⟨small,rfl,rfl,rfl⟩⟩
    | includes seen => exact ⟨_,fun call => inclusion.mpr ⟨_,rfl,search_iff.mpr seen call,rfl⟩⟩
    | yes seen small =>
      exact ⟨some true,fun call =>
        conditional.mpr ⟨true,rfl,search_iff.mpr seen call,small,rfl⟩⟩
    | no seen small =>
      exact ⟨some false,fun call =>
        conditional.mpr ⟨false,rfl,search_iff.mpr seen call,small,rfl⟩⟩

end JsProof.Test262.TemporalYearComposition
