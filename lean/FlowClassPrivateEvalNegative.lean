import FlowClassPrivateEvalBrand
import FlowClassPrivateEvalClasses
import Test262ClassPrivateEvalThrow

/-! Distinguish a missing public method from an eval on a foreign receiver.
    Both errors are TypeErrors and only the latter reaches private access. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.PrivateEval.DirectFlow
open Values Objects FreshFlow
open Flow (Runs)

variable {s t : Fresh.World} {m : PrivateEval.Method} {p : PrivateEval.Pair}

theorem missing_iff {id label} :
    Missing s id label ↔ Fresh.getValue s id label = some .undef := by
  refine ⟨?_,missing⟩
  rintro ⟨_,_,key,got,_⟩
  rw [Fresh.getValue,key]
  dsimp only [Bind.bind,Option.bind]
  rw [Objects.get_iff.mp got]
  rfl

def negative (m : PrivateEval.Method) (p : PrivateEval.Pair) (other : ObjectId) :
    FreshFlow.Task Cause :=
  if m.called = m.name then
    (select m p m.called).bind fun f =>
    (denied (m.activation f other [])).bind fun _ => .done .brand
  else
    (member p.base m.called).bind fun v =>
      if v = .undef then
        match getCallBase v with
        | .typeError => .done .undefinedCall
        | _ => .blocked "unexpected .call base"
      else .blocked "expected an absent public method"

theorem negative_iff {other why} :
    Runs machine (negative m p other) s why t ↔ m.Negative p s other why ∧ s = t := by
  rw [negative]
  constructor
  · intro ran
    split at ran
    · rename_i same
      obtain ⟨_,_,picked,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨chosen,rfl⟩ := select_iff.mp picked
      obtain ⟨⟨⟩,_,failed,last⟩ := Runs.bind_iff.mp rest
      cases last
      obtain ⟨bad,rfl⟩ := denied_iff.mp failed
      exact ⟨.brand same chosen bad,rfl⟩
    · rename_i distinct
      obtain ⟨_,read,last⟩ := member_bind.mp ran
      split at last
      · rename_i eq
        cases eq
        cases last
        exact ⟨.undefinedCall distinct (missing read),rfl⟩
      · cases last
  · rintro ⟨kind,rfl⟩
    cases kind with
    | brand eq picked fail =>
      rw [ite_eq_left eq]
      exact Runs.bind_iff.mpr ⟨_,_,select_iff.mpr ⟨picked,rfl⟩,
        Runs.bind_iff.mpr ⟨_,_,denied_iff.mpr ⟨fail,rfl⟩,.done⟩⟩
    | undefinedCall diff none =>
      rw [ite_eq_right diff]
      refine member_bind.mpr ⟨_,missing_iff.mp none,?_⟩
      rw [ite_eq_left rfl]
      exact .done

def method (m : PrivateEval.Method) : FreshFlow.Task (List PrivateEval.Event) :=
  (classes m).bind fun p =>
  (positive m p).bind fun _ =>
  (receiver m.other.isStatic p.second).bind fun other =>
  (negative m p other).bind fun why =>
  .done [.same m.expect m.expect,.caught why]

theorem method_iff {out} :
    (∃ t, Runs machine (method m) {} out t) ↔ m.Passed out := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨p,_,start,rest⟩ := Runs.bind_iff.mp ran
    obtain ⟨ready,rfl⟩ := classes_iff.mp start
    obtain ⟨⟨⟩,_,ok,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,_,made,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,_,fail,last⟩ := Runs.bind_iff.mp rest
    cases last
    exact ⟨p,_,_,_,_,ready,positive_iff.mp ok,receiver_iff.mp made,
      (negative_iff.mp fail).1,rfl⟩
  · rintro ⟨p,_,_,_,_,ready,ok,made,fail,rfl⟩
    exact ⟨_,Runs.bind_iff.mpr ⟨p,_,classes_iff.mpr ⟨ready,rfl⟩,
      Runs.bind_iff.mpr ⟨(),_,positive_iff.mpr ok,Runs.bind_iff.mpr
        ⟨_,_,receiver_iff.mpr made,Runs.bind_iff.mpr
          ⟨_,_,negative_iff.mpr ⟨fail,rfl⟩,.done⟩⟩⟩⟩⟩

end JsProof.Test262.Classes.PrivateEval.DirectFlow
