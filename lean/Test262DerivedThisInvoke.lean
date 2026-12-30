import Test262TargetSuperClass

/-!
Ordered argument evaluation for explicit super calls. A nested call runs its constructor before testing the already-bound receiver. An abrupt argument cuts off the rest. Unsupported operations are kept distinct from the two ReferenceError exits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DerivedThis
open JsProof.Objects
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open TargetSuper (Why fresh origin Build)
open TopLevel (varProperty)
open CallTarget (global root initial read)

open TargetSuper (args)
abbrev Result := SuperCall.Receipt TargetSuper.State Why ObjectId

inductive Argument where
  | self | field | method | prototype
  | mark | nested
  | number (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Site where
  fn : ObjectId
  parent : ObjectId
  construct : Build
  mark : TargetSuper.State → TargetSuper.Reply V

def asReply : Result → TargetSuper.Reply V
  | (.normal i,s) => (.ok (.object i),s)
  | (.stopped _ e,s) | (.initializer _ e,s) => (.error e,s)

def nested (site : Site) (s : TargetSuper.State) :=
  asReply (SuperCall.run (TargetSuper.ops site.fn site.parent (args []) site.construct) site.fn s)

/-- The property or call needs a receiver before it can do any lookup.
This fragment handles those property forms only on an uninitialized frame. -/
def argument (site : Site) (arg : Argument) (s : TargetSuper.State) : TargetSuper.Reply V :=
  match arg with
  | .number n => (.ok (num n),s)
  | .mark => site.mark s
  | .nested => nested site s
  | .self | .field | .method | .prototype =>
    match TargetSuper.value s with
    | (.error e,t) => (.error e,t)
    | (.ok i,t) =>
      if arg = .self then (.ok (.object i),t) else (.error .outside,t)

def arguments (site : Site) : List Argument → TargetSuper.Evaluate
  | [],s => (.ok [],s)
  | a::rest,s =>
    match argument site a s with
    | (.error e,t) => (.error e,t)
    | (.ok v,t) =>
      match arguments site rest t with
      | (.error e,u) => (.error e,u)
      | (.ok vs,u) => (.ok (v::vs),u)

def run (site : Site) (xs : List Argument) (s : TargetSuper.State) : Result :=
  SuperCall.run (TargetSuper.ops site.fn site.parent (arguments site xs) site.construct) site.fn s

def Invoked (site : Site) (xs : List Argument) (s : TargetSuper.State) :=
  TargetSuper.Ran site.fn site.parent (arguments site xs) site.construct site.fn s

theorem run_iff : run site xs s = result ↔ Invoked site xs s result := SuperCall.run_iff

theorem stopped (head : argument site x s = (.error e,t)) (tail : List Argument) :
    arguments site (x::tail) s = (.error e,t) := by
  rw [arguments,head]

theorem stopped_later (head : argument site x s = (.ok v,t))
    (later : arguments site tail t = (.error e,u)) :
    arguments site (x::tail) s = (.error e,u) := by
  simp only [arguments,head,later]

theorem first_error {site : Site} (found : TargetSuper.parent site.fn s = (.ok site.parent,s))
    (head : argument site x s = (.error e,t)) (tail : List Argument) :
    Invoked site (x::tail) s (.stopped .arguments e,t) :=
  .arguments found (stopped head tail)

theorem duplicate {site : Site} (found : TargetSuper.parent site.fn s = (.ok site.parent,s))
    (actuals : arguments site xs s = (.ok vs,t))
    (prior : t.bound = some old)
    (built : site.construct t.heap site.parent vs site.fn = some (freshId,h)) :
    Invoked site xs s (.stopped .bindThis .duplicate,⟨h,some old⟩) :=
  TargetSuper.super_again found actuals prior built

theorem nested_duplicate {site : Site}
    (found : TargetSuper.parent site.fn s = (.ok site.parent,s)) (prior : s.bound = some old)
    (built : site.construct s.heap site.parent [] site.fn = some (freshId,h))
    (tail : List Argument) :
    Invoked site (.nested::tail) s (.stopped .arguments .duplicate,⟨h,some old⟩) := by
  have inner := TargetSuper.super_again (arguments := args []) found (t:=s) rfl prior built
  have head : argument site .nested s = (.error .duplicate,⟨h,some old⟩) := by
    rw [argument,nested,inner.run]; rfl
  exact first_error found head tail

def missing (s : TargetSuper.State) : TargetSuper.Reply V := (.error .outside,s)

theorem not_ready (site : Site) (h : Store) :
    argument site .self ⟨h,none⟩ = (.error .uninitialized,⟨h,none⟩) ∧
    argument site .field ⟨h,none⟩ = (.error .uninitialized,⟨h,none⟩) ∧
    argument site .method ⟨h,none⟩ = (.error .uninitialized,⟨h,none⟩) ∧
    argument site .prototype ⟨h,none⟩ = (.error .uninitialized,⟨h,none⟩) :=
  ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.DerivedThis
