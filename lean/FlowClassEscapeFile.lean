import FlowClassEscapeLoop
import FlowClassEscapeObserve

/-! The loop discharges an actual indexed read at every iteration.
    Construction uses a single evolving store across the three calls. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentEscape.EscapeFlow
open Objects DescriptorScripts
open Values (Text)
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open ArgumentScripts.MapFlow (Code)

def loop (strict : Bool) (p : Loop) : Code Unit :=
  (actuals p.actuals).bind fun xs =>
  insist (decide (p.start < p.stop)) <|
  insist (decide (p.stop ≤ xs.length)) <|
  insist (decide (xs.length ≤ Arrays.maxLength)) <|
  iterateBounded strict xs p.stop p.start (p.stop - p.start)

theorem loop_iff {strict p h t} :
    Runs machine (loop strict p) h () t ↔ p.Passes strict ∧ h = t := by
  rw [loop,Flow.Linear.runs_iff,sequence,values_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← Flow.Linear.runs_iff,Flow.Linear.insisting,Flow.Linear.insisting,Flow.Linear.insisting,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨lt,bound,small,loop⟩
    obtain ⟨steps,state⟩ := (iterated bound small).mp loop
    exact ⟨⟨lt,bound,small,steps⟩,state⟩
  · rintro ⟨⟨lt,bound,small,steps⟩,state⟩
    exact ⟨lt,bound,small,(iterated bound small).mpr ⟨steps,state⟩⟩

def compile (strict : Bool) : Program → Code Unit
  | .loop p => loop strict p
  | .construct p => constructions strict p

def Traced (strict : Bool) (p : Program) (t : Store) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (compile strict p) ArgumentEscape.initial)
    (Flow.VM.start (.done ()) t)

theorem completes_iff {strict p} :
    (∃ t, Traced strict p t) ↔ Completes strict p := by
  cases p with
  | loop p =>
    constructor
    · rintro ⟨t,ran⟩; exact (loop_iff.mp (Flow.VM.execution_iff.mp ran)).1
    · exact fun ok => ⟨_,Flow.VM.execution_iff.mpr (loop_iff.mpr ⟨ok,rfl⟩)⟩
  | construct p =>
    constructor
    · rintro ⟨t,ran⟩; exact ⟨t,sequence_iff.mp (Flow.VM.execution_iff.mp ran)⟩
    · rintro ⟨t,steps⟩; exact ⟨t,Flow.VM.execution_iff.mpr (sequence_iff.mpr steps)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (FrameScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ ∃ t, Traced strict p t

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ArgumentEscape.Pass strict effective := by
  constructor
  · rintro ⟨a,b,ts,p,l,r,ran⟩
    exact ⟨a,b,ts,p,l,r,completes_iff.mp ran⟩
  · rintro ⟨a,b,ts,p,l,r,ok⟩
    exact ⟨a,b,ts,p,l,r,completes_iff.mpr ok⟩

end JsProof.Test262.ArgumentEscape.EscapeFlow
