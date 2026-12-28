import ObjectGlobalFunction
import Test262RegExpFunctionRealm

/-! A top-level variable and a trailing same-name FunctionDeclaration
share one initialized global binding. The other variable receives
the new literal after declaration instantiation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFunction
open Objects
open Values (Text)
open RegExpIterator (globalId)
open RegExpCursor (Context create allocated)
open StringScripts (World getter)
open PrimitiveHome (key)

inductive Expect where
  | miss
  | test (value : Bool)
  | compare
  deriving Lean.ToExpr

structure Program where
  name : String
  receiver : String
  source : Text
  literal : RegExpSyntax.Literal
  expected : Expect
  deriving Lean.ToExpr

def start (p : Program) : Option (Context × World) := do
  let t ← GlobalVar.bindFunction globalId prepared (key p.name) fn
  let u ← GlobalVar.introduce globalId t (key p.receiver)
  let (c,v) := create p.literal u
  let w ← GlobalVar.place globalId v (key p.receiver) (.object c.id)
  return (c,w)

def Ready (p : Program) (c : Context) (w : World) :=
  ∃ t u v, GlobalVar.FunctionBound globalId getter prepared (key p.name) fn t ∧
    (∀ strict, GlobalVar.Introduced globalId strict t (key p.receiver) u) ∧
    create p.literal u = (c,v) ∧ u.node c.id = none ∧ c.code = p.literal.code ∧
    ∀ strict, GlobalVar.Placed globalId getter strict v (key p.receiver) (.object c.id) w

theorem ready (ok : start p = some (c,w)) : Ready p c w := by
  obtain ⟨t,decl,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,slot,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,set,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨t,u,_,GlobalVar.functionBound getter decl,GlobalVar.introduced slot,rfl,
    (allocated p.literal u).1,(allocated p.literal u).2.2,GlobalVar.placed getter set⟩

theorem different (ok : Ready p c w) : key p.name ≠ key p.receiver := by
  obtain ⟨_,_,_,bound,introVar,_⟩ := ok
  obtain ⟨o,_,node,empty,_⟩ := introVar false
  obtain ⟨_,_,_,_,_,_,both⟩ := bound
  obtain ⟨first,next,_,slot,assigned,_,created,_,_⟩ := both false
  simp only [GlobalVar.env,TopLevel.Env.assign,TopLevel.find,slot,TopLevel.varProperty] at assigned
  cases assigned
  rw [Option.some.inj (node.symm.trans created)] at empty
  intro same
  rw [← same,Object.own_put] at empty
  cases empty

end JsProof.Test262.RegExpFunction
