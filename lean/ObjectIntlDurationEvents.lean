import ObjectIntlDurationInspect

/-!
Operational certificates for the ordered use of option slots. A
rejected unit cannot trigger a read of a later property. The concrete
Walk witnesses Get on exactly the recorded keys of one ordinary bag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Styles
open Digits.Access (Walk walk Plain)
variable {o : Object} {two : Bool} {base : Form} {prev : Option Form} {ks : List Axis} {a : Answer}

inductive Run (o : Object) (two : Bool) (base : Form) : Option Form → List Axis → Answer → Prop where
  | done {prev : Option Form} {a : Answer} :
      last o base = some a → Run o two base prev [] a
  | invalid {prev : Option Form} {k : Axis} {ks : List Axis} {names : List String} {e : Reason} :
      resolveUnit o two base prev k = some ⟨names,.error e⟩ →
      Run o two base prev (k::ks) ⟨names,.error e⟩
  | unit {prev : Option Form} {k : Axis} {ks : List Axis} {names : List String} {r : Setting} {tail : Answer} :
      resolveUnit o two base prev k = some ⟨names,.ok r⟩ →
      Run o two base (previous k r prev) ks tail →
      Run o two base prev (k::ks) (tail.prepend k r names)

theorem Run.finished (run : Run o two base prev ks a) : scan o two base prev ks = some a := by
  induction run with
  | done end_ => exact end_
  | invalid bad => rw [scan,bad];rfl
  | unit hit _ later =>
    rw [scan,hit]
    dsimp only [Bind.bind,Option.bind]
    rw [later];rfl

theorem scanned (ok : scan o two base prev ks = some a) :
    Run o two base prev ks a := by
  induction ks generalizing a prev with
  | nil => exact .done ok
  | cons k ks ih =>
    rw [scan] at ok
    obtain ⟨⟨names,r⟩,step,rest⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | error reason =>
      cases rest
      exact .invalid step
    | ok r =>
      obtain ⟨t,made,last⟩ := Assign.bind_some_iff.mp rest
      cases last
      exact .unit step (ih made)

inductive Chosen (o : Object) (two : Bool) : Answer → Prop where
  | reject {e} : localesOK o = true → main o = some (.error e) → Chosen o two ⟨prelude,.error e⟩
  | selected {f : Form} {a : Answer} : localesOK o = true → main o = some (.ok f) →
      Run o two f none ordered a → Chosen o two (a.prefixing prelude)

theorem resolved (ok : resolve o two = some a) : Chosen o two a := by
  have defaults : localesOK o = true := by
    cases h : localesOK o with
    | false => rw [resolve,h] at ok;cases ok
    | true => rfl
  rw [resolve,defaults] at ok
  dsimp only [guard,ite_true,Bind.bind,Option.bind,Pure.pure] at ok
  cases r : main o with
  | none => rw [r] at ok; cases ok
  | some choice =>
    rw [r] at ok
    cases choice with
    | error e => cases ok; exact .reject defaults r
    | ok f =>
      obtain ⟨u,hit,last⟩ := Assign.bind_some_iff.mp ok
      cases last
      exact .selected defaults r (scanned hit)

structure Observed {S : Type} (h : Heap S) (i : ObjectId) (o : Object) (two : Bool) (a : Answer) :
    Prop where
  setup : h.node i = some o
  choices : Chosen o two a
  trace : ∀ call, Walk call h i o a.reads

theorem observed {S : Type} {h : Heap S} {i : ObjectId}
    (node : h.node i = some o) (base : h.node 0 = some {}) (plain : Plain o)
    (eq : resolve o two = some a) : Observed h i o two a :=
  ⟨node,resolved eq,fun call => walk call base node plain _⟩

end JsProof.Objects.Intl.Duration.Styles
