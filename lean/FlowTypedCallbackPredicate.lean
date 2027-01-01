import FlowTypedCallbackChangeFile
import Test262TypedCallbackPredicate

/-! Sequence the copy task before all independent mutation trials.
Each call has its own initial image, event history, and output store. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackPredicateComposition
open TypedCallbackPredicate
open TypedCallbackChange (Task selected Factories)
open TypedCallbackChangeComposition (Visit visit_iff factories_iff)
open TypedArrayFamily (Factory)
open Objects.TypedArrays (Element)

inductive Commands (f : Factory) (k : Element) (le : Bool) : List Task → Prop where
  | nil : Commands f k le []
  | next {q : Task} {qs : List Task} :
    Visit q k (selected q f) le → Commands f k le qs → Commands f k le (q::qs)

theorem commands_iff {f : Factory} {k : Element} {le : Bool} {qs : List Task} :
    Commands f k le qs ↔ TypedCallbackPredicate.Commands f k le qs := by
  constructor
  · intro ran
    induction ran with
    | nil => exact .nil
    | next head _ ih => exact .next (visit_iff.mp head) ih
  · intro ran
    induction ran with
    | nil => exact .nil
    | next head _ ih => exact .next (visit_iff.mpr head) ih

def Passed (p : TypedCallbackPredicate.Program) :=
  ∀ flags half little, Factories (fun f k => Commands f k little p.tasks)
    (p.family.elements half) (TypedArraySetup.factories .mutable flags)

theorem passed_iff {p : TypedCallbackPredicate.Program} :
    Passed p ↔ TypedCallbackPredicate.Passed p :=
  ⟨fun all flags half little => (factories_iff fun _ _ => commands_iff).mp (all flags half little),
    fun all flags half little => (factories_iff fun _ _ => commands_iff).mpr (all flags half little)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCallbackPredicate.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedCallbackPredicate.Tokens}
    {p : TypedCallbackPredicate.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedCallbackPredicate.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedCallbackPredicateComposition
