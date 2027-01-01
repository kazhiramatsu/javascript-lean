import FlowMachine
import Test262TemporalBoundaryNext

/-!
Small checked programs for Temporal arrays. Each program fixes a typed
witness format. Once supplied, the VM is deterministic, even when a
script specification admits more than one choice of unobserved slots.
The VM returns a proposition. Passing also requires a proof of that
proposition, including each non-computable side condition in the trace.
Witnesses cannot manufacture a skipped check or skip a blocked instruction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDense
open Objects Objects.Temporal
open GeneratorMeta (V key)
open TemporalMerge (Calendars)
open TemporalBoundary (Host)
open TemporalBoundary.Dense
open Flow (Runs)
variable {S α β : Type} {w t u m : World S} {a b l h : Calendars}
  {i j : ObjectId} {n : Nat} {v : V} {vs : List V} {r : Host}

abbrev State (S : Type) := World S × Calendars
abbrev Code (S : Type) := Flow.Plan (State S) Empty Unit Prop
abbrev expansion {S : Type} : Flow.Expansion (State S) Empty Unit := Empty.elim

structure Program (S : Type) where
  Input : Type
  code : Input → Code S

def Trace (x : Code S) (s : State S) (q : Prop) (f : State S) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start x s) (Flow.VM.start (.done q) f)

def Pass (p : Program S) (w : World S) (a : Calendars) (t : World S) (b : Calendars) : Prop :=
  ∃ i q, Trace (p.code i) (w,a) q (t,b) ∧ q

variable {p x y : Program S} {q q' : Prop}

theorem trace_iff {c : Code S} {s z : State S} :
    Trace c s q z ↔ Runs (Flow.plain expansion) c s q z := Flow.VM.execution_iff

theorem pass_iff :
    Pass p w a t b ↔ ∃ i q, Runs (Flow.plain expansion) (p.code i) (w,a) q (t,b) ∧ q :=
  exists_congr fun _ => exists_congr fun _ => and_congr trace_iff Iff.rfl

private theorem sameResult {x : Flow.Plan (State S) Empty Unit α} {s z z' : State S} {i j : α}
    (left : Runs (Flow.plain expansion) x s i z)
    (right : Runs (Flow.plain expansion) x s j z') : i = j ∧ z = z' := by
  induction left generalizing z' with
  | done => cases right; exact ⟨rfl,rfl⟩
  | read _ ih => cases right with | read run => exact ih run
  | write _ ih => cases right with | write run => exact ih run
  | request => contradiction

theorem fixed {c : Code S} {s z z' : State S} (first : Trace c s q z)
    (other : Trace c s q' z') : q = q' ∧ z = z' :=
  sameResult (trace_iff.mp first) (trace_iff.mp other)

def seq (x y : Program S) : Program S :=
  ⟨x.Input × y.Input, fun hint =>
    (x.code hint.1).bind fun first => (y.code hint.2).bind fun second =>
      .done (first ∧ second)⟩

theorem seq_iff :
    Pass (seq x y) w a t b ↔ ∃ u l, Pass x w a u l ∧ Pass y u l t b := by
  constructor
  · intro ok
    obtain ⟨⟨i,j⟩,q,run,hq⟩ := pass_iff.mp ok
    obtain ⟨p,⟨u,l⟩,one,second⟩ := Runs.bind_iff.mp run
    obtain ⟨r,⟨m,c⟩,two,done⟩ := Runs.bind_iff.mp second
    obtain ⟨rfl,same⟩ := Runs.done_iff.mp done
    cases same
    exact ⟨u,l,pass_iff.mpr ⟨i,p,one,hq.1⟩,pass_iff.mpr ⟨j,r,two,hq.2⟩⟩
  · rintro ⟨u,l,hx,hy⟩
    obtain ⟨i,p,one,hp⟩ := pass_iff.mp hx
    obtain ⟨j,r,two,hr⟩ := pass_iff.mp hy
    exact pass_iff.mpr ⟨⟨i,j⟩,p ∧ r,Runs.bind_iff.mpr
      ⟨p,(u,l),one,Runs.bind_iff.mpr ⟨r,(t,b),two,.done⟩⟩,hp,hr⟩

def choose (f : α → Program S) : Program S :=
  ⟨(i : α) × (f i).Input,fun note => (f note.1).code note.2⟩

theorem choose_iff {f : α → Program S} :
    Pass (choose f) w a t b ↔ ∃ i, Pass (f i) w a t b := by
  constructor
  · rintro ⟨⟨i,j⟩,q,ran,valid⟩
    exact ⟨i,j,q,ran,valid⟩
  · rintro ⟨i,j,q,ran,valid⟩
    exact ⟨⟨i,j⟩,q,ran,valid⟩

end JsProof.Test262.TemporalDense
