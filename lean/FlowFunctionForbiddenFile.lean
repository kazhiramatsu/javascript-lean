import FlowFunctionForbiddenInvoke

/-! Keep the helper extension fixed over the whole call and expose both
the resulting descriptor and the returned observation to any continuation.
The scope and final counter are checked on opposite sides of the call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FunctionForbiddenComposition
open Classes.Restricted (Probe Own Suffix)
open Classes.RestrictedFlow (World Seen machine projection)
open FunctionRestricted (Shape Binding Entry)
open Flow (Runs)

open Classes.RestrictedFlow (require require_bind expand final)
open FunctionRestricted (Finished)
open Flow.VM (start)

def initial (p : FunctionRestricted.Program) (h : Own) : World := ⟨h,p.initial⟩

def run (p : FunctionRestricted.Program) : Code Seen :=
  (require (p.scoped = true)).bind fun _ =>
    (invoke p.binding p.probe p.suffix).bind fun result =>
      .read fun after => (require (after.count = p.final)).bind fun _ => .done result

def Trace (p : FunctionRestricted.Program) (h : Own) (seen : Seen) (t : World) : Prop :=
  Flow.VM.Trace expand (start (run p) (initial p h)) (start (.done seen) t)

def Finishes (p : FunctionRestricted.Program) (h : Own) : Prop := ∃ seen t, Trace p h seen t

def Success (p : FunctionRestricted.Program) (strict : Bool) : Prop :=
  Finishes p .absent ∧ ∀ h, h.Allowed strict (strict || p.binding.directive) → Finishes p h

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith FunctionRestricted.lexAll strict effective ts ∧
    FunctionRestricted.parse ts = some p ∧ Success p strict

variable {p : FunctionRestricted.Program} {h : Own} {seen : Seen} {t : World}
  {strict : Bool} {effective : String}

theorem trace_iff :
    Trace p h seen t ↔
      Finished p h ∧ projection p.suffix = seen ∧ final (initial p h) p.probe = t := by
  rw [Trace,Flow.VM.execution_iff,run,require_bind,Runs.bind_iff]
  constructor
  · rintro ⟨scope,_,_,call,last⟩
    obtain ⟨entry,worked,rfl⟩ := invoke_iff.mp call
    obtain ⟨ok,bound,rfl⟩ := body_iff.mp worked
    rw [Runs.read_iff,require_bind,Runs.done_iff] at last
    obtain ⟨count,rfl,rfl⟩ := last
    exact ⟨⟨scope,entry,ok,bound,count⟩,rfl,rfl⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact ⟨ok.names,_,_,invoke_iff.mpr ⟨ok.invocation,
      body_iff.mpr ⟨ok.assertions,ok.exactRange,rfl⟩,rfl⟩,
      .read (require_bind.mpr ⟨ok.count,.done⟩)⟩

theorem composed {A : Type} {k : Seen → Code A} {a : A} :
    Flow.VM.Trace expand (start ((run p).bind k) (initial p h)) (start (.done a) t) ↔
      Finished p h ∧ Flow.VM.Trace expand
        (start (k (projection p.suffix)) (final (initial p h) p.probe)) (start (.done a) t) := by
  rw [Flow.VM.execution_iff,Runs.bind_iff,Flow.VM.execution_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨ok,rfl,rfl⟩ := trace_iff.mp (Flow.VM.execution_iff.mpr first)
    exact ⟨ok,last⟩
  · rintro ⟨ok,last⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp (trace_iff.mpr ⟨ok,rfl,rfl⟩),last⟩

theorem finishes_iff : Finishes p h ↔ Finished p h := by
  constructor
  · rintro ⟨_,_,run⟩; exact (trace_iff.mp run).1
  · exact fun ok => ⟨_,_,trace_iff.mpr ⟨ok,rfl,rfl⟩⟩

theorem success_iff : Success p strict ↔ p.Success strict := by
  constructor
  · exact fun r => ⟨finishes_iff.mp r.1,fun h ok => finishes_iff.mp (r.2 h ok)⟩
  · exact fun r => ⟨finishes_iff.mpr r.1,fun h ok => finishes_iff.mpr (r.2 h ok)⟩

theorem robust (p : FunctionRestricted.Program) : p.check = true ↔ Success p false :=
  p.sloppy_iff.trans success_iff.symm

theorem failure (bad : p.check = false) : ¬Finishes p Classes.Restricted.alternative :=
  fun ok => FunctionRestricted.Program.witness bad (finishes_iff.mp ok)

theorem pass_iff : Pass strict effective ↔ FunctionRestricted.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,lex,parsed,ok⟩; exact ⟨ts,p,lex,parsed,success_iff.mp ok⟩
  · rintro ⟨ts,p,lex,parsed,ok⟩; exact ⟨ts,p,lex,parsed,success_iff.mpr ok⟩

theorem pass {src header body : String} {ts : FunctionRestricted.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : FunctionRestricted.lexAll body = .ok ts) (read : FunctionRestricted.parse ts = some p)
    (ok : p.check = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith _ bind comment tokens mode,read,success_iff.mpr (FunctionRestricted.Program.success ok mode)⟩

theorem Pass.effects (proof : Pass strict effective) :
    ∃ ts p, LexedWith FunctionRestricted.lexAll strict effective ts ∧
      FunctionRestricted.parse ts = some p ∧
      ∀ h, h.Allowed strict (strict || p.binding.directive) →
        Trace p h (projection p.suffix) (final (initial p h) p.probe) := by
  obtain ⟨ts,p,lex,parsed,accepted⟩ := proof
  exact ⟨ts,p,lex,parsed,fun h ok => trace_iff.mpr ⟨finishes_iff.mp (accepted.2 h ok),rfl,rfl⟩⟩

end JsProof.Test262.FunctionForbiddenComposition
