import FlowClassMethodInstance
import FlowClassMethodInvoke
import FlowClassMethodQuery
import Test262SuperMethod

/-! The VM starts from the same initial heap as the Test262 model,
    and finishes at exactly its final heap. The ordinary method probes
    distinguish a home object from the parent searched for a definition
    and from a receiver which may itself be a subclass instance. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperMethod.MethodFlow
open Values (Text)
open Objects (ObjectId Object)
open GeneratorMeta (V key str)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open Objects.Compound.Property (Hooks)

def compile (strict : Bool) : Program → Code Unit
  | .lookup host p => lookupProbe strict host p
  | .receiver host method field =>
    (receive strict host).bind fun site => runSite site method (some field)
  | .instance => instanceReceiver.bind fun site => runSite site (.dot "method") none

theorem compiled (strict p) :
    effect (compile strict p) Delete.initial =
      (p.run strict).map fun t => ((),t) := by
  cases p with
  | lookup host p => exact lookup_effect ..
  | receiver host method field =>
    rw [compile,Program.run,sequence,receive_effect]
    cases receiverSite strict host with
    | none => rfl
    | some site => exact site_effect site method (some field)
  | «instance» =>
    rw [compile,Program.run,sequence,instance_receiver]
    cases instanceSite with
    | none => rfl
    | some site => exact site_effect site (.dot "method") none

def Execution (strict : Bool) (p : Program) (h : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile strict p) Delete.initial)
    (Flow.VM.start (.done ()) h)

theorem execution_iff {strict p h} :
    Execution strict p h ↔ Passed strict p h := by
  rw [Execution,Flow.Linear.trace_iff,compiled,← run_iff]
  cases p.run strict with
  | none => exact ⟨(by intro no; cases no),(by intro no; cases no)⟩
  | some t =>
    constructor <;> intro eq <;> cases eq <;> rfl

theorem unique {strict p h t} (a : Execution strict p h) (b : Execution strict p t) :
    h = t := (execution_iff.mp a).unique (execution_iff.mp b)

theorem checked_iff {strict : Bool} {p : Program} :
    p.check strict = true ↔ ∃ h, Execution strict p h := by
  rw [check_iff]
  exact ⟨fun ⟨_,ok⟩ => ⟨_,execution_iff.mpr ok⟩,fun ⟨_,ok⟩ => ⟨_,execution_iff.mp ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Execution strict p h

theorem pass_iff {strict effective} : Pass strict effective ↔ SuperMethod.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,tokens,parsed,trace⟩
    exact ⟨_,_,_,tokens,parsed,execution_iff.mp trace⟩
  · rintro ⟨_,_,_,tokens,parsed,passed⟩
    exact ⟨_,_,_,tokens,parsed,execution_iff.mpr passed⟩

end JsProof.Test262.SuperMethod.MethodFlow
