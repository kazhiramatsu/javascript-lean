import Test262FunctionAnonymousBindingRead

/-! Each following assertion receives the heap that includes all previously constructed functions. Quantify the compiler permissions over exactly the admitted source bodies. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAnonymousBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open AsyncNamedScope (Environment descend named)

inductive Ran (g : Gate) (e : Scope) : Store → Program → Store → Prop where
  | done : Ran g e h [] h
  | next {s : Site} : Evaluates g e h s.source s.nested (.text s.expected) t →
    Ran g e t rest u → Ran g e h (s::rest) u

def Allows (g : Gate) : Program → Prop
  | [] => True
  | s::ss => (∀ c, compile s.source = some c → Permits g s.source c) ∧ Allows g ss

def Verified (p : Program) :=
  ∀ g (e : Scope) h, AsyncNamedScope.get e.realm = none → Allows g p → ∃ t, Ran g e h p t

theorem verified {p} (ok : check p = true) : Verified p := by
  induction p with
  | nil => exact fun _ _ h _ _ => ⟨h,.done⟩
  | cons s ss ih =>
    intro g e h absent allowed
    have good := Bool.and_eq_true_iff.mp ok
    obtain ⟨c,parsed,n,result⟩ := accepted good.1
    have step := executed absent h (allowed.1 c parsed) parsed
    rw [← n,result] at step
    obtain ⟨t,tail⟩ := ih good.2 g e (endState h c) absent allowed.2
    exact ⟨t,.next step tail⟩

theorem available (p : Program) : Allows ⟨fun _ => true,fun _ => true⟩ p := by
  induction p with
  | nil => trivial
  | cons s ss ih => exact ⟨fun _ _ => ⟨rfl,fun _ _ => rfl⟩,ih⟩

end JsProof.Test262.FunctionAnonymousBinding
