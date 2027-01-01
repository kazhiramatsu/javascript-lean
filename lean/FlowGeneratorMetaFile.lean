import FlowGeneratorMetaDriver

/-! A file must reach a terminal VM state from the selected helper realm.
    Neither the event count nor a proposed post-state is trusted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Seen Term Role Frame Body Field Command Event Probe Trial)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMeta (Helpers Tokens lexAll parse)
open Flow.VM (start)

def run (p : GeneratorMeta.Program) : Code (List Event) :=
  insist (p.commands.any Command.observes) (driver p.commands)

def Trace (helper : Helpers) (p : GeneratorMeta.Program) (es : List Event) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (start (run p) {helpers := helper}) (start (.done es) t)

def Success (helper : Helpers) (p : GeneratorMeta.Program) : Prop := ∃ es t, Trace helper p es t

def Pass (helper : Helpers) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Success helper p

variable {p : GeneratorMeta.Program} {helper : Helpers} {strict : Bool} {effective : String}

theorem trace_iff {es : List Event} {t : World} :
    Trace helper p es t ↔ p.commands.any Command.observes = true ∧
      GeneratorMeta.Ran {helpers := helper} p.commands (es,t) := by
  rw [Trace,Flow.VM.execution_iff,run,← driver_iff]
  cases p.commands.any Command.observes with
  | false =>
    constructor
    · intro bad; cases bad
    · intro bad; cases bad.1
  | true => exact ⟨fun ok => ⟨rfl,ok⟩,fun ok => ok.2⟩

theorem success_iff : Success helper p ↔ p.Success helper := by
  constructor
  · rintro ⟨es,t,trace⟩
    obtain ⟨seen,ran⟩ := trace_iff.mp trace
    exact ⟨seen,es,t,ran,ran.count⟩
  · rintro ⟨seen,es,t,ran,_⟩
    exact ⟨es,t,trace_iff.mpr ⟨seen,ran⟩⟩

theorem checked : p.check helper = true ↔ Success helper p :=
  GeneratorMeta.check_iff.trans success_iff.symm

theorem pass_iff : Pass helper strict effective ↔ GeneratorMeta.Pass helper strict effective := by
  constructor
  · rintro ⟨ts,p,lex,read,run⟩
    exact ⟨ts,p,lex,read,success_iff.mp run⟩
  · rintro ⟨ts,p,lex,read,run⟩
    exact ⟨ts,p,lex,read,success_iff.mpr run⟩

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check helper = true) (strict : Bool) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,checked.mp ok⟩

theorem Pass.effects (file : Pass helper strict effective) :
    ∃ ts p es t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      Trace helper p es t ∧ es.length = (p.commands.filter Command.observes).length ∧
      ∀ other u, Trace helper p other u → (es,t) = (other,u) := by
  obtain ⟨ts,p,lex,read,es,t,trace⟩ := file
  have ran := (trace_iff.mp trace).2
  exact ⟨ts,p,es,t,lex,read,trace,ran.count,fun _ _ h => ran.unique (trace_iff.mp h).2⟩

end JsProof.Test262.GeneratorMetaComposition
