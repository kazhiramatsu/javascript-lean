import Test262SpeciesIdentityCall
import ObjectToDescriptor

/-! The helper parameter named by the second argument is ignored.
Evaluate descriptor.get once and keep the same heap for getter.name.
An object reference takes the right branch of the logical AND. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.SpeciesIdentity
open Objects
open Values (Text)
open SpeciesMeta (Family Site World initial root base fnProto sees seen refers Knows known knows)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Symbols (Constant)
open TopLevel (Env)

structure Row where
  site : Site
  expected : Text
  deriving Lean.ToExpr

def eligible (h : World) : Option Names → Site → Bool
  | none,_ => true
  | some d,.species f => active d h f
  | some _,.field _ => false

def Eligible (h : World) : Option Names → Site → Prop
  | none,_ => True
  | some d,.species f => Activated d h f
  | some _,.field _ => False

theorem eligibility (ok : eligible h decl s = true) : Eligible h decl s := by
  cases decl with
  | none => trivial
  | some d =>
    cases s with
    | species f => exact activated ok
    | field p => cases ok

def inspect (decl : Option Names) (h : World) (r : Row) : Option World := do
  guard (eligible h decl r.site)
  let (_,t) ← SpeciesMeta.query h r.site
  guard (sees t r.site.getter (key "name") (.primitive (.text r.expected)))
  return t

structure Inspected (decl : Option Names) (h : World) (r : Row) (t : World) : Prop where
  arguments : Eligible h decl r.site
  resolved : ∃ j, SpeciesMeta.Queried h r.site j t ∧
    Reads t j IntrinsicOwn.Part.getter.key (.object r.site.getter)
  right : Properties.truthy (.object r.site.getter) = true
  returned : Reads t r.site.getter (key "name") (.primitive (.text r.expected))
  keeps : ∀ {i o}, h.node i = some o → t.node i = some o

theorem inspected (ok : inspect d h r = some t) : Inspected d h r t := by
  obtain ⟨_,setup,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,u⟩,step,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,found,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  have got := SpeciesMeta.queried step
  exact ⟨eligibility (GeneratorMeta.guarded setup),⟨j,got,got.getter⟩,rfl,
    seen (GeneratorMeta.guarded found),got.fresh.preserves⟩

def inspectAll (d : Option Names) : World → List Row → Option World
  | h,[] => some h
  | h,r::rs => do inspectAll d (← inspect d h r) rs

inductive Checked (d : Option Names) : World → List Row → World → Prop where
  | done : Checked d h [] h
  | more : Inspected d h r t → Checked d t rs u → Checked d h (r :: rs) u

theorem checked (ok : inspectAll d h rows = some u) : Checked d h rows u := by
  induction rows generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    obtain ⟨_,step,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (inspected step) (ih rest)

end JsProof.Test262.SpeciesIdentity
