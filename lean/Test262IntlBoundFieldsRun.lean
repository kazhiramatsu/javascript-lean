import Test262IntlBoundFieldsPair
import Test262IntlBoundFieldsShape

/-!
The accessor path and source binding determine the built-in's contract.
Attribute comparisons and enumeration require the same function identity.
Reject an unexpected helper or a reversed own-key list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlBoundFields
open Values Objects


open Intl.Bound (Service)
open GeneratorMeta (num str)

def agrees (s : Service) : Request → Bool
  | .length n => decide (arity s = n)
  | .name t => decide (t = [])
  | .order x y => decide ([x,y] = names)

def Matches (s : Service) : Request → Prop
  | .length n => arity s = n ∧ Probe s "length" (num n) (num (n-1))
  | .name t => t = [] ∧ Probe s "name" (.primitive (.text t)) (str "unlikelyValue")
  | .order x y => Listed s [x,y] ∧ [x,y] = [GeneratorMeta.ascii "length",GeneratorMeta.ascii "name"]

theorem matched {s r} (ok : agrees s r = true) : Matches s r := by
  cases r with
  | length n =>
    have eq : arity s = n := of_decide_eq_true ok
    rw [← eq];exact ⟨rfl,length_probe s⟩
  | name v =>
    have eq : v = [] := of_decide_eq_true ok
    rw [eq];exact ⟨rfl,name_probe s⟩
  | order x y =>
    have eq : [x,y] = names := of_decide_eq_true ok
    exact ⟨eq.symm ▸ listed s,eq⟩

def check : Program → Bool
  | .back s e => IntlConstruction.verify false ⟨s,.back e⟩
  | .cache s => IntlBound.check (binding s)
  | .inspect s test => IntlBound.check (binding s) && agrees s test

def Observed : Program → Prop
  | .back s e => IntlConstruction.Passed false ⟨s,.back e⟩
  | .cache s => s.key ∈ IntlAPI.getters s.name ∧ ∀ strict, Pair s strict
  | .inspect s test => (∀ strict, IntlBound.Verified strict (binding s)) ∧ Shape s ∧ Matches s test

theorem observed {p} (ok : check p = true) : Observed p := by
  cases p with
  | back s e => exact IntlConstruction.verified ok
  | cache s => exact ⟨(IntlBound.verified (p:=binding s) ok false).getterPath,paired s⟩
  | inspect s r =>
    rw [check,Bool.and_eq_true] at ok
    exact ⟨IntlBound.verified ok.1,shape_exposed s,matched ok.2⟩

def verify (profile : Profile) (p : Program) := decide (p.profile = profile) && check p
def Passed (profile : Profile) (p : Program) := p.profile = profile ∧ Observed p

theorem verified {profile p} (ok : verify profile p = true) : Passed profile p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,observed ok.2⟩

end JsProof.Test262.IntlBoundFields
