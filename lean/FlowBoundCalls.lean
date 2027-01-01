import FlowBoundMethods
import Test262BoundInvocation

/-! A bound method dispatches through a target request. Construction
has an independent newTarget and can replace the newly allocated this.
Observations inspect the returned identity in the post-call store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundCalls
open BoundInvocation
open DescriptorScripts (Store V)
open Flow.BoundMethods (dispatch invoke instantiate construct)
open Flow.VM (Trace)
open Objects.Assign (bind_some_iff)

abbrev Input := BoundInvocation.Program

def Call (strict : Bool) (p : Input) (s : Installed) (v : V) (t : Store) :=
  Trace (dispatch (BoundInvocation.call strict p.fn))
    (Flow.VM.start (invoke s.binding .undef (p.actual.map bindingValue)) s.heap)
    (Flow.VM.start (.done (.normal v)) t)

def New (strict : Bool) (p : Input) (s : Installed) (v : V) (t : Store) :=
  ∃ i, Trace (instantiate (build strict p.fn))
    (Flow.VM.start (construct s.binding s.wrapper .ordinary (p.actual.map bindingValue)
      s.wrapper) s.heap) (Flow.VM.start (.done (.normal i)) t) ∧ v = .object i

def Executes (strict : Bool) (p : Input) (s : Installed) (v : V) (t : Store) :=
  if p.instanceName.isSome then New strict p s v t else Call strict p s v t

variable {strict : Bool} {p : Input} {s : Installed} {v : V} {t : Store}

theorem call_iff : Call strict p s v t ↔ Called strict p s v t := by
  unfold Call
  rw [Flow.BoundMethods.call_trace,← dispatched_iff,dispatched]
  constructor
  · exact fun hit => bind_some_iff.mpr ⟨_,hit,rfl⟩
  · intro ok
    obtain ⟨⟨tag,u⟩,made,rest⟩ := bind_some_iff.mp ok
    cases tag <;> cases rest
    exact made

theorem new_iff : New strict p s v t ↔ Constructed strict p s v t := by
  rw [← constructed_iff,constructed]
  constructor
  · rintro ⟨i,call,rfl⟩
    exact bind_some_iff.mpr ⟨_,Flow.BoundMethods.new_trace.mp call,rfl⟩
  · intro ok
    obtain ⟨⟨tag,u⟩,made,rest⟩ := bind_some_iff.mp ok
    cases tag with
    | normal i =>
      cases rest
      exact ⟨i,Flow.BoundMethods.new_trace.mpr made,rfl⟩
    | _ => cases rest

theorem execution_iff : Executes strict p s v t ↔ BoundInvocation.Ran strict p s v t := by
  unfold Executes BoundInvocation.Ran
  cases p.instanceName.isSome with
  | true => exact new_iff
  | false => exact call_iff

theorem unique {x : V} {u : Store}
    (first : Executes strict p s v t) (other : Executes strict p s x u) :
    v = x ∧ t = u :=
  Prod.mk.inj (Option.some.inj
    ((BoundInvocation.run_iff.mpr (execution_iff.mp first)).symm.trans
      (BoundInvocation.run_iff.mpr (execution_iff.mp other))))

def Accepted (strict : Bool) (p : Input) :=
  p.observations.isEmpty = false ∧ wellScoped p = true ∧
    ∃ s, BoundInvocation.bind p = some s ∧ s.binding.args = p.bound.map bindingValue ∧
      ∃ v t, Executes strict p s v t ∧ ∀ q ∈ p.observations, Witness s v t q

theorem accepted_iff : Accepted strict p ↔ Completes strict p :=
  and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => exists_congr fun _ => and_congr execution_iff Iff.rfl

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Accepted strict p

theorem pass_iff {src} : Pass strict src ↔ BoundInvocation.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => accepted_iff

end JsProof.Test262.BoundCalls
