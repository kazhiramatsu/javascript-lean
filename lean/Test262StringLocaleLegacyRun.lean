import Test262StringLocaleRealm

/-! The string and object comparisons have identical operand order to
the direct casing profiles. The selected method and the transformation
domain belong to the no-argument locale profile. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringLocaleLegacy
open Objects
open Values (Text)
open StringScripts (World Eval)
open StringCalls (Input ops)
open StringLocale (site)
open StringCaseLegacy (Guard Invocation strict)

def invoke (c : Invocation) : Eval Text := fun h => do
  let (r,t) ← c.base.eval h
  let m := site c.direction
  let (.normal fn,u) ← m.lookup t r | none
  if fn = m.value then
    let (.ok s,z) ← Strings.LocaleCase.run Strings.LocaleCase.admitted c.direction ops u r | none
    return (s,z)
  else none

def Invoked (h : World) (c : Invocation) (s : Text) (z : World) :=
  ∃ r t u, c.base.eval h = some (r,t) ∧
    StringMethodLoan.Resolved (site c.direction) t r u ∧
    Strings.LocaleCase.Normal Strings.LocaleCase.admitted c.direction ops u r s z ∧
    ∀ engine, Strings.LocaleCase.Observed engine →
      Strings.LocaleCase.execute engine c.direction ops u r = some (.ok s,z)

theorem invoked (ok : invoke c h = some (s,z)) : Invoked h c s z := by
  obtain ⟨⟨r,t⟩,base,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨read,found,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next fn u =>
    split at rest
    next eq =>
      subst fn
      obtain ⟨result,hit,finish⟩ := Assign.bind_some_iff.mp rest
      split at finish
      next =>
        cases finish
        have normal := Strings.LocaleCase.normal_iff.mp hit
        exact ⟨r,t,u,base,StringMethodLoan.resolved found,normal,fun _ h => normal.runs h.agrees⟩
      next => cases finish
    next => cases rest
  next => cases rest


def observe (h : World) (g : Guard) : Option World := do
  let (s,t) ← invoke g.left h
  let (v,u) ← g.right.eval t
  if strict s v = g.negate then return u else none

def Skipped (h : World) (g : Guard) (u : World) :=
  ∃ s t v, Invoked h g.left s t ∧ g.right.eval t = some (v,u) ∧
    (if g.negate then !(strict s v) else strict s v) = false

theorem skipped (ok : observe h g = some u) : Skipped h g u := by
  obtain ⟨⟨s,t⟩,call,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,b⟩,rhs,finish⟩ := Assign.bind_some_iff.mp rest
  dsimp only at finish
  split at finish
  next eq =>
    cases finish
    refine ⟨s,t,v,invoked call,rhs,?_⟩
    rw [eq]
    cases g.negate <;> rfl
  next => cases finish

end JsProof.Test262.StringLocaleLegacy
