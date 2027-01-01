import FlowClassOrderSequence
import Test262ComputedOrder
import FlowRun

/-! A single execution exposes the evaluated key list and the heap left
    by the last assertion. Both are determined by the parsed program. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedOrder.OrderFlow
open Values Objects Classes.ClassFlow
open Classes (Store)
open Classes.WithComputed (constantBody applyAccess)
open Flow (Runs)

variable {h t : Store} {env : Env} {f : Frame}

variable {p : Program} {log : List Key}

def compile (p : Program) : ProgramStep (List Key) :=
  (begin p.site).bind fun f =>
  (members p.env f p.items).bind fun log =>
  (tests p.env f p.probes).bind fun _ => .done log

def Execution (p : Program) (log : List Key) (t : Store) :=
  Eval (compile p) Classes.empty log t

theorem execution_iff : Execution p log t ↔
    ∃ f start ready, ComputedOrder.begin p.site = some (f,start) ∧
      Installed p.env f start p.items log ready ∧ Observed p.env f ready p.probes t := by
  rw [Execution,Eval,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,initial,more⟩
    obtain ⟨_,_,defined,more⟩ := Runs.bind_iff.mp more
    obtain ⟨⟨⟩,_,seen,last⟩ := Runs.bind_iff.mp more
    cases last
    exact ⟨_,_,_,begin_iff.mp initial,members_iff.mp defined,tests_iff.mp seen⟩
  · rintro ⟨_,_,_,initial,defined,seen⟩
    exact ⟨_,_,begin_iff.mpr initial,Runs.bind_iff.mpr
      ⟨_,_,members_iff.mpr defined,Runs.bind_iff.mpr ⟨(),_,tests_iff.mpr seen,.done ..⟩⟩⟩

theorem unique {xs} (left : Execution p log h) (right : Execution p xs t) :
    log = xs ∧ h = t :=
  (Flow.VM.execution_iff.mp left).deterministic (Flow.VM.execution_iff.mp right)

theorem effects_iff : (∃ log h, Execution p log h) ↔ Effects p := by
  constructor
  · rintro ⟨log,h,ran⟩
    obtain ⟨_,_,_,initial,defined,seen⟩ := execution_iff.mp ran
    exact ⟨_,_,log,_,h,initial,defined,seen⟩
  · rintro ⟨_,_,_,_,_,initial,defined,seen⟩
    exact ⟨_,_,execution_iff.mpr ⟨_,_,_,initial,defined,seen⟩⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ ∃ log h, Execution p log h

theorem pass_iff {strict src} : Pass strict src ↔ ComputedOrder.Pass strict src := by
  constructor
  · rintro ⟨_,_,lexed,parsed,ran⟩
    exact ⟨_,_,lexed,parsed,effects_iff.mp ran⟩
  · rintro ⟨_,_,lexed,parsed,effects⟩
    exact ⟨_,_,lexed,parsed,effects_iff.mpr effects⟩

end JsProof.Test262.ComputedOrder.OrderFlow
