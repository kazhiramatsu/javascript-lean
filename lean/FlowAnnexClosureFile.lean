import FlowAnnexClosureSequence
import Test262AnnexClosure

/-!
The complete plan computes the closure, invokes it before frame
release, and uses the resulting lexical cells for the two later calls.
Only successful assertions reach the final state. Exhaustion of the
transient alias and unbounded reuse of the saved one follow from it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexClosureComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexClosure (Closure)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {p : Closure} {r z : State} {f v : V} {strict : Bool} {alias : Object}


open AnnexClosure (Cells once settled fresh preserved recovered check lex parse Linked)
open AnnexConflictComposition (release release_iff)
variable {q : AnnexClosure.Program} {t : Cells}

def warmup (p : Closure) (alias : Object) (f : V) : Code State (Object × V × Cells) :=
  .read fun r =>
    (isolate (Cells.mk f .undef .undef) (call r alias p.home f p.assigned .original)).bind
      fun result => (release p.home).bind fun _ => .done (alias,f,result.2)

theorem warmup_eq (p : Closure) :
    effect (warmup p (preserved p) p.self) p.realm =
      some ((preserved p,p.self,once p),recovered p) := by
  have original : Trace (call p.realm (preserved p) p.home p.self p.assigned .original)
      (Cells.mk p.self .undef .undef) p.output (once p) :=
    call_iff.mpr (AnnexClosure.call_iff.mp (AnnexClosure.first p))
  have exit : Trace (release p.home) p.realm () (recovered p) := release_iff.mpr rfl
  rw [warmup,effect,sequence,isolate_eq,trace_iff.mp original]
  dsimp only [Bind.bind,Option.bind,Option.map]
  rw [sequence,trace_iff.mp exit]
  rfl

def run (p : Closure) :=
  (setup p).bind fun found => warmup p found.1 found.2

theorem run_eq (p : Closure) :
    effect (run p) {} = some ((preserved p,p.self,once p),recovered p) := by
  rw [run,sequence,setup_eq]
  exact warmup_eq p

def execute (q : AnnexClosure.Program) : Code State Cells :=
  (run q.closure).bind fun stored =>
    .read fun r =>
      (isolate stored.2.2 (assertions q r stored.1 stored.2.1)).bind fun out =>
        .done out.2

theorem execute_iff :
    Trace (execute q) {} t r ↔ check q = true ∧ settled q.closure = t ∧ recovered q.closure = r := by
  rw [Trace,trace_iff,execute,sequence,run_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [effect,sequence,isolate_eq]
  constructor
  · intro done
    obtain ⟨⟨⟨⟨⟩,u⟩,w⟩,step,last⟩ := GeneratorMeta.unpack done
    cases last
    change (effect (checks q) (once q.closure)).map (fun p => (p,recovered q.closure)) =
      some (((),u),w) at step
    cases observed : effect (checks q) (once q.closure) with
    | none => rw [observed] at step;cases step
    | some v =>
      rw [observed] at step
      cases step
      obtain ⟨ok,eq⟩ := checks_iff.mp (trace_iff.mpr observed)
      exact ⟨ok,eq,rfl⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact GeneratorMeta.repack
      (congrArg (Option.map (fun p => (p,recovered q.closure)))
        (trace_iff.mp (checks_iff.mpr ⟨ok,rfl⟩))) rfl

def Observed (q : AnnexClosure.Program) := ∃ t r, Trace (execute q) {} t r

theorem check_iff : check q = true ↔ Observed q :=
  ⟨fun ok => ⟨_,_,execute_iff.mpr ⟨ok,rfl,rfl⟩⟩,fun ⟨_,_,run⟩ => (execute_iff.mp run).1⟩

theorem observed_iff : Observed q ↔ AnnexClosure.Observed q :=
  check_iff.symm.trans AnnexClosure.check_iff

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {src : String} : Pass strict src ↔ AnnexClosure.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => observed_iff

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {src : String} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  AnnexClosure.replay (pass_iff.mp ok)

theorem no_strict (src : String) : ¬ Pass true src := fun h => nomatch h.1

theorem argument {src : String} (ok : Pass strict src) :
    ∃ ts q t, LexedWith lex strict src ts ∧ Linked ts q ∧
      Trace (execute q) {} t (recovered q.closure) ∧
      (∀ v u, ¬ Trace (invoke q.closure .initialBV) t v u) ∧
      ∀ n, Trace (repeatSaved q.closure n) t () t := by
  obtain ⟨_,ts,p,lexed,read,t,r,run⟩ := ok
  obtain ⟨_,rfl,rfl⟩ := execute_iff.mp run
  exact ⟨_,_,_,lexed,AnnexClosure.linked read,run,consumed p.closure,stable p.closure⟩

end JsProof.Test262.AnnexClosureComposition
