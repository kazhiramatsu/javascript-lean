import FlowClassTrapFrameStep

/-! Connect the complete file, including declarations and proxy setup,
    to the same ordered list of calls and checks and to the final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

def Executed (w : World) (xs : List Command) (es : List Event) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Batches.compile command xs) w) (Flow.VM.start (.done es) t)

theorem commands_effect (w xs) :
    effect (Flow.Batches.compile command xs) w = execute w xs :=
  Flow.Linear.Journal.exact_run (walk := execute) command_effect (fun _ => rfl) (by
    intro s c cs
    rw [execute]
    cases step s c with
    | none => rfl
    | some p =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases execute p.2 cs <;> rfl) xs w

theorem executed_iff {w xs es t} :
    Executed w xs es t ↔ Ran w xs (es,t) := by
  rw [Executed,Flow.Linear.trace_iff,commands_effect,execute_iff]

theorem append {w xs ys es t} :
    Executed w (xs ++ ys) es t ↔
      ∃ pre u post, Executed w xs pre u ∧ Executed u ys post t ∧ es = pre ++ post :=
  Flow.Linear.Journal.append

def compile (p : Program) (helper : Bool) : Flow.Linear.Code World (List Event) :=
  (storeCell.embed (start p.setup helper)).bind fun _ =>
  Flow.Batches.compile command p.commands

def File (p : Program) (helper : Bool) (es : List Event) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (compile p helper) (publish p.setup {})) (Flow.VM.start (.done es) t)

theorem compiled (p helper) :
    effect (compile p helper) (publish p.setup {}) = p.run helper := by
  rw [compile,sequence,Flow.Linear.Cell.embedded,Program.run]
  dsimp only [storeCell,publish]
  rw [start_effect]
  cases eq : p.setup.start helper with
  | none => rfl
  | some w =>
    obtain ⟨a,t⟩ := w
    have same : a = p.setup.trap := active_eq eq
    subst a
    exact commands_effect ..

theorem file_iff {p helper es t} :
    File p helper es t ↔ ∃ w, p.setup.start helper = some w ∧ Ran w p.commands (es,t) := by
  rw [File,Flow.Linear.trace_iff,compiled,Program.run]
  exact Objects.Assign.bind_some_iff.trans (exists_congr fun _ => and_congr Iff.rfl execute_iff)

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p es t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    File p helper es t ∧ audited es = true

theorem pass_iff {helper strict effective} :
    Pass helper strict effective ↔ ProxyCall.Pass helper strict effective := by
  constructor
  · rintro ⟨ts,p,es,t,l,r,file,used⟩
    obtain ⟨w,start,ran⟩ := file_iff.mp file
    exact ⟨ts,p,l,r,w,es,t,start,ran,used⟩
  · rintro ⟨ts,p,l,r,w,es,t,start,ran,used⟩
    exact ⟨ts,p,es,t,l,r,file_iff.mpr ⟨w,start,ran⟩,used⟩

end JsProof.Test262.ProxyCall.TrapFlow
