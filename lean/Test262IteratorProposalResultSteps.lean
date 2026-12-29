import Test262IteratorProposalResultRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalResult
open Objects
open GeneratorMeta (V key guarded)
open IteratorProposalSequence (Memory data home value hooks Read Generated generated)
open IteratorProposalFinite (Delivered Accepts delivered accepted opened)
open IteratorProposalValidation (request)
open IteratorProposalCall (Bound linked)
open IteratorCrossBrand (nextFn)
open IteratorPlan (static_get)
open Iteration.Proposal (validate Started)

def Prior (h : Memory) (i : ObjectId) (t : Memory) : Option Bool → Prop
  | none => h = t
  | some done =>
    Read h i Keyed.Constructor.nextKey (.object nextFn) ∧
    ∃ j, (hooks i).call nextFn (.object i) [] h = (.normal (.object j),t) ∧
      Read t j IteratorResult.valueKey .undef ∧
      Read t j IteratorResult.doneKey (.primitive (.flag done))

theorem previous {h i d t} (ok : prior h i d = some t) : Prior h i t d := by
  cases d with
  | none => cases ok; rfl
  | some b =>
    unfold prior at ok
    obtain ⟨_,field,ok⟩ := Assign.bind_some_iff.mp ok
    cases ran : (hooks i).call nextFn (.object i) [] h with
    | mk a u =>
      rw [ran] at ok
      cases a with
      | normal v =>
        cases v with
        | object j =>
          obtain ⟨_,read,ok⟩ := Assign.bind_some_iff.mp ok
          obtain ⟨_,done,ok⟩ := Assign.bind_some_iff.mp ok
          cases ok
          exact ⟨static_get (of_decide_eq_true (guarded field)),j,ran,
            static_get (of_decide_eq_true (guarded read)),static_get (of_decide_eq_true (guarded done))⟩
        | _ => cases ok
      | _ => cases ok

def Executed (h : Memory) (ns : List Nat) (q : Statement) (z : Memory) :=
  ∃ i t u plan k r v answer,
    (q.borrow = true → Bound h q.method) ∧
    Generated h ns i t ∧ Prior t i u q.afterStep ∧
    (q.borrow = false → Read u i (key q.method.name) (.object q.method.id)) ∧
    validate (request q.method (value q.size) .undef) = .accept plan ∧
    Started (IteratorProposalSequence.context i) u (request q.method (value q.size) .undef)
      (.object i) (.normal (k,r),v) ∧
    Delivered v i r plan answer z ∧ (data z).invalid = false ∧ Accepts z answer q.expect

theorem executed {h ns q z} (ok : execute h ns q = some z) : Executed h ns q z := by
  unfold execute at ok
  obtain ⟨_,before,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,t⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,pre,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,own,ok⟩ := Assign.bind_some_iff.mp ok
  dsimp only at ok
  cases val : validate (request q.method (value q.size) .undef) with
  | reject => rw [val] at ok; cases ok
  | accept p =>
    rw [val] at ok
    obtain ⟨⟨status,v⟩,captured,ok⟩ := Assign.bind_some_iff.mp ok
    cases status with
    | normal pair =>
      obtain ⟨k,r⟩ := pair
      obtain ⟨⟨ans,w⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,test,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      refine ⟨i,t,u,p,k,r,v,ans,?_,generated made,previous pre,?_,val,opened captured,
        delivered ran,of_decide_eq_true (guarded valid),accepted (guarded test)⟩
      · intro yes
        have found := guarded before
        rw [yes,Bool.not_true,Bool.false_or] at found
        exact linked found
      · intro no
        have found := guarded own
        rw [no,Bool.false_or] at found
        exact static_get (of_decide_eq_true found)
    | _ => cases ok

inductive Runs (ns : List Nat) : Memory → List Statement → Memory → Prop where
  | nil : Runs ns h [] h
  | cons : Executed h ns q t → Runs ns t qs u → Runs ns h (q::qs) u

theorem ran {ns h qs u} (ok : run ns h qs = some u) : Runs ns h qs u := by
  induction qs generalizing h with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (executed one) (ih rest)

def Verified (p : Program) := ∃ t, Runs p.yields home p.statements t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases out : run p.yields home p.statements with
  | none => rw [out] at ok; cases ok
  | some t => exact ⟨_,ran out⟩

end JsProof.Test262.IteratorProposalResult
