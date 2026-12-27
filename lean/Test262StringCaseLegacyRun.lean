import Test262StringMethodLoan
import Test262StringCase
import Test262StringCallScripts

/-! Evaluate the receiver, resolve the member, then run the intrinsic
on that same receiver. The right side of the comparison is evaluated
last. A newly constructed String wrapper cannot strictly equal the
primitive return value, even when its [[StringData]] is identical. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCaseLegacy
open Objects
open Strings.Casing (Direction)
open Values (Text)
open StringScripts (World Eval)
open StringCalls (Input ops origin)
open StringMethodLoan (Site)

def site (d : Direction) : Site :=
  ⟨(StringCase.method d).property,match d with | .lower => 23 | .upper => 24⟩

def initial : World :=
  let props := [Direction.lower,.upper].map fun d => ((site d).key,BoxedBrand.link (site d).id)
  let start := StringScripts.initial.setNode origin (StringScripts.boxPrototype origin props)
  {start with nodes := start.nodes ++ [{},{}]}

theorem distinct : (site .lower).id ≠ (site .upper).id := by decide

theorem installed (d : Direction) :
    StringGuard.Listed (StringCase.method d) ∧
    StringMethodLoan.Resolved (site d) initial (.object origin) initial := by
  refine ⟨StringGuard.listed _,StringMethodLoan.resolved ?_⟩
  cases d <;> rfl

structure Invocation where
  base : Input
  direction : Direction
  deriving Lean.ToExpr

def invoke (c : Invocation) : Eval Text := fun h => do
  let (r,t) ← c.base.eval h
  let m := site c.direction
  let (.normal fn,u) ← m.lookup t r | none
  if fn = m.value then
    let (.ok s,z) ← Strings.Casing.run c.direction ops u r | none
    return (s,z)
  else none

def Invoked (h : World) (c : Invocation) (s : Text) (z : World) :=
  ∃ r t u, c.base.eval h = some (r,t) ∧
    StringMethodLoan.Resolved (site c.direction) t r u ∧
    Strings.Casing.Normal c.direction ops u r s z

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
        exact ⟨r,t,u,base,StringMethodLoan.resolved found,Strings.Casing.normal_iff.mp hit⟩
      next => cases finish
    next => cases rest
  next => cases rest

structure Guard where
  left : Invocation
  negate : Bool
  right : Input
  deriving Lean.ToExpr

def strict (s : Text) : Objects.Value → Bool
  | .primitive d => Harness.strict (.text s) d
  | _ => false

theorem boxed_distinct (s : Text) (i : ObjectId) : strict s (.object i) = false := rfl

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

end JsProof.Test262.StringCaseLegacy
