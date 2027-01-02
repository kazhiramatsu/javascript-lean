import JModelAtomicLoop

/-!
The replay counts the expanded trials, with one additional intrinsic
type check for waitAsync. The gate is proved up to the first possible
memory access. No model of races or inter-agent waiting is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AtomicGate
open Test262 Test262.AtomicAccess
open Flow.Linear (Code)
open AsyncMachine (Ends)
variable {S A : Type} {seed : Index S} {k : Tail S A} {s t : World S}
  {p : AtomicAccess.Program} {out : Report} {mode : Bool}

def summary (p : AtomicAccess.Program) : Report :=
  ⟨(if p.typeCheck then 1 else 0) + (schedule p.roster).length,true⟩

def execute (p : AtomicAccess.Program) (seed : Index S) (k : Tail S A) : Code (World S) Report :=
  Flow.Linear.insist p.ready ((loop p.op seed k (schedule p.roster)).bind fun _ => .done (summary p))

def hooks (p : AtomicAccess.Program) := (schedule p.roster).flatMap Trial.hooks

theorem summary_eq (p : AtomicAccess.Program) : summary p = ⟨p.probes,true⟩ := by
  rw [summary,schedule,length,AtomicAccess.Program.probes]

theorem execution (mode : Bool) :
    Ends (execute p seed k) s out t ↔
      AtomicAccess.Runs mode p out ∧ recordHooks (hooks p) s = t := by
  rw [execute,AsyncMachine.checked,AsyncMachine.bind]
  constructor
  · rintro ⟨ready,⟨⟩,u,visits,result⟩
    obtain ⟨each,rfl⟩ := loop_iff.mp visits
    rw [all] at each
    obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (AsyncMachine.relation.mp result)
    exact ⟨⟨ready,(traversal _).mp each,summary_eq _⟩,rfl⟩
  · rintro ⟨ok,rfl⟩
    refine ⟨ok.ready,(),_,loop_iff.mpr ⟨?_,rfl⟩,
      AsyncMachine.relation.mpr (Flow.Runs.done_iff.mpr ⟨(summary_eq p).trans ok.finished.symm,rfl⟩)⟩
    rw [all]
    exact (traversal _).mpr ok.each

def Result (includes : Includes) (p : AtomicAccess.Program) :=
  p.roster.includes = includes ∧ p.op.slots.length = p.args.length ∧
    ∀ (S A : Type) (seed : Index S) (k : Tail S A) hs u,
      Ends (execute p seed k) (hs,u) ⟨p.probes,true⟩ (hs ++ hooks p,u)

theorem result_iff {includes : Includes} :
    Result includes p ↔ p.roster.includes = includes ∧ ∃ out, AtomicAccess.Runs mode p out := by
  constructor
  · rintro ⟨same,_,done⟩
    have run := done Unit Unit (fun s => (.ok 0,s)) (fun _ => .blocked "memory operation") [] ()
    exact ⟨same,_,((execution mode).mp run).1⟩
  · rintro ⟨same,out,ok⟩
    have h := ok.finished
    subst out
    exact ⟨same,ok.complete.1,fun _ _ _ _ _ _ => (execution mode).mpr ⟨ok,rfl⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W}
    {includes : Includes} {src : String} :
    PassAs includes mode src ↔ Accepted sys w AtomicAccess.lex AtomicAccess.parse
      mode src (Result includes) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,out,lex,read,roster,ok⟩
    exact ⟨ts,p,lex,read,(result_iff (mode := mode)).mpr ⟨roster,out,ok⟩⟩
  · rintro ⟨ts,p,lex,read,ok⟩
    obtain ⟨roster,out,run⟩ := (result_iff (mode := mode)).mp ok
    exact ⟨ts,p,out,lex,read,roster,run⟩

end JsProof.JSCert.Registered.AtomicGate
