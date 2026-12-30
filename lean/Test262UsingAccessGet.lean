import Test262UsingAccessInput

/-!
Use the ordinary getter callback table and retain each effect on the post-Get heap. Read-count fields use the declared name, including asyncDisposeReadCount. A failed callback cannot be converted into an absent method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open ResourceEffect (Getter Code)
def touch (env : Env) (name : String) (i : Nat) (h : World) :
    ResourceEffect.Access → Option World
  | .count => ResourceEffect.increment env h i name
  | other => ResourceEffect.touched env h i other

def Subject.absentValue : Subject → V
  | .double (.nullish false) .. => .primitive .null
  | _ => .undef

def getMethod (sub : Subject) (env : Env) (owner : ObjectId) (receiver : V)
    (args : List V) (h : World) : Option (V × World) := do
  guard args.isEmpty
  let .object i := receiver | none
  let g ← ResourceEffect.searchCode owner env.getters
  let t ← touch env (countName sub.stored) i h g.access
  match g.result with
  | some code => return ResourceEffect.returned t owner code
  | none => return (sub.absentValue,t)

def hooks (sub : Subject) (env : Env) : UsingRun.Hooks :=
  {symbol:=ResourceStack.marker, callable:=ResourceStack.callable, call:=fun i x args h =>
    match getMethod sub env i x args h with
    | some (v,t) => (.normal v,t)
    | none => (.typeError,h)}

inductive Obtained (sub : Subject) (env : Env) (owner : ObjectId)
    (receiver : V) (args : List V) (h : World) : V × World → Prop where
  | nil : args = [] → receiver = .object i →
      ResourceEffect.searchCode owner env.getters = some g → g.result = none →
      touch env (countName sub.stored) i h g.access = some t →
      Obtained sub env owner receiver args h (sub.absentValue,t)
  | method : args = [] → receiver = .object i →
      ResourceEffect.searchCode owner env.getters = some g → g.result = some code →
      touch env (countName sub.stored) i h g.access = some t →
      ResourceEffect.returned t owner code = (.object idx,u) → t.node idx = none →
      ResourceEffect.callback env u idx = some code →
      Obtained sub env owner receiver args h (.object idx,u)

theorem obtained {sub env owner receiver args h out}
    (ok : getMethod sub env owner receiver args h = some out) :
    Obtained sub env owner receiver args h out := by
  obtain ⟨_,empty,more⟩ := unpack ok
  have noArgs := List.isEmpty_iff.mp (guarded empty)
  cases receiver with
  | primitive | symbol => cases more
  | object i =>
    obtain ⟨g,found,more⟩ := unpack more
    obtain ⟨t,did,last⟩ := unpack more
    cases result : g.result with
    | none =>
      rw [result] at last
      cases last
      exact .nil noArgs rfl found result did
    | some c =>
      obtain ⟨idx,u,made,free,ready,_⟩ := ResourceEffect.captured found result t
      rw [result] at last
      change some (ResourceEffect.returned t owner c) = some out at last
      rw [made] at last
      cases last
      exact .method noArgs rfl found result did made free ready

theorem getter_effect {sub env owner receiver args h v u}
    (ok : (hooks sub env).call owner receiver args h = (.normal v,u)) :
    Obtained sub env owner receiver args h (v,u) := by
  unfold hooks at ok
  dsimp only at ok
  cases f : getMethod sub env owner receiver args h with
  | none => rw [f] at ok; cases ok
  | some out =>
    obtain ⟨result,t⟩ := out
    rw [f] at ok; cases ok
    exact obtained f

end JsProof.Test262.UsingAccess
