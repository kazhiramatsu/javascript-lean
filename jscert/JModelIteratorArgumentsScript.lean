import JModelCommandProfiles
import Test262IteratorArguments

/-! Resolve the iterator at the point of dispatch. The receiver, request
and returned heap need not be the same at different invocations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorArgumentsScript
open Test262 Commands
open IteratorArguments
variable {h z : IteratorArguments.State} {xs : List Command} {strict : Bool} {src : String}

theorem single : Implements IteratorArguments.run (fun s x t => IteratorArguments.Step s t x) :=
  step_iff

theorem sequence_iff : Steps h xs z ↔ Trace IteratorArguments.run h xs z := by
  apply from_steps single
  · intro a b
    constructor
    · intro ok; cases ok; rfl
    · rintro rfl; exact .nil
  · intro a l rest b
    constructor
    · intro ok
      cases ok with
      | next hit tail => exact ⟨_,hit,tail⟩
    · rintro ⟨_,hit,tail⟩; exact .next hit tail

def observed (p : IteratorArguments.Program) :=
  p.body.any (fun cmd => match cmd with | .invoke _ => true | _ => false) = true

theorem parsed_observation {tokens p} (accept : parse tokens = some p) : observed p := by
  unfold parse at accept
  obtain ⟨cmds,_,rest⟩ := GeneratorMeta.unpack accept
  obtain ⟨_,guarded,last⟩ := GeneratorMeta.unpack rest
  cases last
  exact GeneratorMeta.guarded guarded

theorem at_dispatch {xs ys q}
    (tr : Trace IteratorArguments.run h (xs ++ .invoke q :: ys) z) :
    ∃ s i v out, Trace IteratorArguments.run h xs s ∧
      IteratorTrace.localValue s.heap "it" = some (.object i) ∧
      IteratorPlan.staticRead s.heap i (IteratorTrace.property q.request) =
        some (.object (intrinsic q.request)) ∧
      IteratorTrace.Dispatched (hooks s) s.heap i q.request (.normal v,out) ∧
      (IteratorTrace.data out).invalid = false ∧ resultMatches out v q.expected = true ∧
      Trace IteratorArguments.run (saveHeap s out) ys z := by
  obtain ⟨s,t,before,hit,after⟩ := at_call.mp tr
  obtain ⟨i,v,out,recv,lookup,call,valid,ok,rfl⟩ := request_iff.mp hit
  exact ⟨s,i,v,out,before,recv,lookup,call,valid,ok,after⟩

def Script := File lexAll parse (fun _ => some ({} : IteratorArguments.State))
  IteratorArguments.Program.body IteratorArguments.run observed

theorem file : IteratorArguments.Pass strict src ↔ Script strict src :=
  fresh_file (rel := Steps) (items := IteratorArguments.Program.body) parsed_observation sequence_iff

end JsProof.JSCert.Registered.IteratorArgumentsScript
