import FlowSwitchMatchInvoke
import FlowSeries
import Test262SwitchMatch

/-!
The probe list uses one allocation history. Splitting the list
retains the exact world and saved result of the prefix. The complete
entry point builds any initial box before evaluating the first argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SwitchMatchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open SwitchMatch (V Term Key numeric)
open TryFlowComposition (Implements Block)
open GeneratorMeta (strict)
variable {s t : World} {v : V} {k : Key} {r : TryFlow.Result Atom}
open SwitchMatch (Body Clause Simple)
open TryLoopComposition (build builds)
open SwitchMatch (Probe Run)
variable {f : SwitchMatch.Function} {n : Int} {x y : SwitchMatch.Run} {q : Probe} {qs rs : List Probe} {p : SwitchMatch.Program}

open SwitchMatch (lex parse check)

def prepare (p : SwitchMatch.Program) : Code SwitchMatch.Run Unit :=
  let first : World := {n := p.n.map SwitchMatch.booleanNumber}
  .write ⟨first,none⟩ <| match p.box with
    | none => .done ()
    | some n =>
      (isolate first (allocate n)).bind fun
      | (.object i,s) => .write ⟨{s with x := some i},none⟩ (.done ())
      | _ => .blocked "expected an initial box"

theorem prepare_eq (p : SwitchMatch.Program) (s : SwitchMatch.Run) :
    store (prepare p) s = some p.start := by
  unfold prepare SwitchMatch.Program.start SwitchMatch.initial
  cases p.box <;> rfl

def run (f : SwitchMatch.Function) := Flow.Series.compile (step f)

theorem run_eq (f : SwitchMatch.Function) (qs : List Probe) (x : SwitchMatch.Run) :
    store (run f qs) x = SwitchMatch.run f qs x := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih =>
    rw [run,Flow.Series.compile,SwitchMatch.run]
    exact store_after (step_eq ..) ih

theorem run_iff : Trace (run f qs) x () y ↔ SwitchMatch.Trace f qs x y := by
  rw [Trace,store_trace,run_eq,SwitchMatch.run_iff]

theorem append : Trace (run f (qs ++ rs)) x () y ↔
    ∃ z, Trace (run f qs) x () z ∧ Trace (run f rs) z () y :=
  Flow.Series.trace_append

theorem frame (ran : Trace (run f qs) x () y) :
    SwitchMatch.Frame x.world y.world :=
  (run_iff.mp ran).frame

def evaluate (p : SwitchMatch.Program) :=
  (prepare p).bind fun _ => run p.f p.probes

def Observed (p : SwitchMatch.Program) :=
  ∃ u, Trace (evaluate p) ⟨{},none⟩ () u

theorem observed_iff : Observed p ↔ SwitchMatch.Observed p := by
  apply exists_congr; intro u
  rw [evaluate,Trace,store_trace,store_prefix (prepare_eq ..),run_eq,SwitchMatch.run_iff]

theorem check_iff : check p = true ↔ Observed p :=
  SwitchMatch.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ SwitchMatch.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  SwitchMatch.replay (pass_iff.mp ok)

end JsProof.Test262.SwitchMatchComposition
