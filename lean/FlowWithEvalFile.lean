import FlowWithEvalRecover

/-!
A complete sloppy script has a single final heap, starting from its
literal objects. The read of the unaffected outer p1 follows from the
update itself. It is not assumed by the accepting program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.WithEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Completion)
open Objects.Compound
open WithEnvironment (Action)
open GeneratorMeta (V key num str flag)
open WithEval (globalScope environment)
open WithEval (Store Atom Item Update Access Probe Check Recovery scope)
variable {h t u : Store} {v : V} {op : Update} {p : WithEval.Program}

open WithEval (lex parse check)

def run (p : WithEval.Program) : Code Store Unit :=
  (create p).bind fun _ =>
  (update p.update).bind fun _ =>
  (recover p.handler).bind fun _ => checks p.tests

theorem run_eq (p) : store (run p) (seed p) = WithEval.run p := by
  rw [run,store_then,create_eq,WithEval.run]
  change store (Flow.Plan.bind _ _) _ = _
  rw [store_bind,update_eq]
  apply continue_eq;rintro ⟨x,t⟩
  rw [store_then,recover_eq]
  exact continue_eq (checks_eq _)

theorem stages : Trace (run p) (seed p) () t ↔
    ∃ v h u, Trace (update p.update) p.start v h ∧
      Trace (recover p.handler) h () u ∧ Trace (checks p.tests) u () t := by
  rw [run,then_iff]
  have prep : Trace (create p) (seed p) () p.start := store_trace.mpr (create_eq p)
  constructor
  · rintro ⟨a,formed,tail⟩
    cases (unique formed prep).2
    obtain ⟨x,h,act,rest⟩ := bind_iff.mp tail
    obtain ⟨u,caught,checked⟩ := then_iff.mp rest
    exact ⟨x,h,u,act,caught,checked⟩
  · rintro ⟨x,h,u,act,caught,checked⟩
    exact ⟨_,prep,bind_iff.mpr ⟨x,h,act,then_iff.mpr ⟨u,caught,checked⟩⟩⟩

def Observed (p : WithEval.Program) := ∃ t, Trace (run p) (seed p) () t

theorem observed_iff : Observed p ↔ WithEval.Observed p := by
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨x,h,u,act,caught,checked⟩ := stages.mp ok
    have unaffected := (outside (outer := p.outer) (old := p.old) (caught := p.handler.isSome) act).2
    rw [Trace,trace_iff,load_eq] at unaffected
    exact ⟨x,h,u,t,update_iff.mp act,unaffected,recover_iff.mp caught,checks_iff.mp checked⟩
  · rintro ⟨x,h,u,t,act,_,caught,checked⟩
    exact ⟨t,stages.mpr ⟨x,h,u,update_iff.mpr act,recover_iff.mpr caught,checks_iff.mpr checked⟩⟩

theorem check_iff : check p = true ↔ Observed p :=
  WithEval.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ WithEval.Pass strict src := by
  constructor
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  WithEval.replay (pass_iff.mp ok)

theorem no_strict (src) : ¬ Pass true src := fun h => nomatch h.1

theorem Pass.result {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p t, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Trace (run p) (seed p) () t ∧ WithEval.run p = some t ∧
      ∀ u, Trace (run p) (seed p) () u → u = t := by
  obtain ⟨mode,ts,p,lexed,parsed,t,ran⟩ := ok
  exact ⟨mode,ts,p,t,lexed,parsed,ran,(run_eq p).symm.trans (store_trace.mp ran),
    fun _ used => (unique used ran).2⟩

end JsProof.Test262.WithEvalComposition
