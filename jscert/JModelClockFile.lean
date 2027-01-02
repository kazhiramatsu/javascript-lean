import JModelClockSeries
import JModelPipeline

/-!
Parse and run a date getter file for every supplied clock and live
realm. Statements share the declaration environment, the same heap and
the same clock stream. Removing the policy gives an executable VM trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ClockRead
open Test262 Test262.DateGetter
open Objects Objects.Dates
open DateRealm (Live Holds Created Resolved)
open GeneratorMeta (V key ascii unpack repack)
open Flow (Plan Runs System)
variable {S : Type} {r : DateRealm.Realm} {m base : Method} {i : ObjectId}
  {w t u : World S} {e out : Epoch} {clock : Clock} {env : DateExpr.Env}
  {k : Nat} {now : Int} {q : DateGetter.Row} {xs ys rows : List DateGetter.Row}

variable {p : DateGetter.Program} {src body : String} {strict : Bool}
  {tokens : TemporalLex.Tokens}

def execute (r : DateRealm.Realm) (clock : Clock) (body : String) :
    Code S (DateGetter.Program × DateExpr.Env) :=
  (decode TemporalLex.lexAll DateGetter.parse body).bind fun p =>
    match DateExpr.declare [] p.decls with
    | none => .blocked "unsupported date declarations"
    | some env =>
      (series env clock r 0 (p.first::p.rest)).bind fun _ => .done (p,env)

theorem execute_iff (lex : TemporalLex.lexAll body = .ok tokens)
    (parsed : DateGetter.parse tokens = some p) (decls : DateExpr.Declared [] p.decls env)
    (pre : Live r p.first.method w) :
    Runs (machine r) (execute r clock body) w (p,env) t ↔
    DateGetter.Calls env clock r 0 w (p.first::p.rest) t := by
  rw [execute,decode,lex]
  dsimp only
  rw [parsed]
  dsimp only [Plan.bind]
  rw [declarations.mpr decls]
  dsimp only
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,done⟩
    obtain ⟨_,rfl⟩ := Runs.done_iff.mp done
    exact (series_iff pre).mp first
  · exact fun ran => ⟨(),_,(series_iff pre).mpr ran,.done⟩

def Source (strict : Bool) (src : String) :=
  ∃ header body tokens p env,
    src = script strict (header ++ body) ∧ headerOK header = true ∧
    TemporalLex.lexAll body = .ok tokens ∧ DateGetter.parse tokens = some p ∧
    DateExpr.Declared [] p.decls env ∧
    ∀ (S : Type) (r : DateRealm.Realm) (w : World S) (clock : Clock),
      Live r p.first.method w →
      ∃ t, Runs (machine r) (execute r clock body) w (p,env) t ∧
        w.extendsHeap t ∧ t.heap.nodes.length = w.heap.nodes.length + (p.first::p.rest).length

theorem file : DateGetter.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨ts,p,⟨header,body,same,comment,lex⟩,parsed,env,decls,ok⟩
    refine ⟨header,body,ts,p,env,same,comment,lex,parsed,decls,?_⟩
    intro S r w clock pre
    obtain ⟨t,ran,_⟩ := ok S r w clock pre
    exact ⟨t,(execute_iff lex parsed decls pre).mpr ran,extent ran⟩
  · rintro ⟨header,body,ts,p,env,same,comment,lex,parsed,decls,ok⟩
    refine ⟨ts,p,⟨header,body,same,comment,lex⟩,parsed,env,decls,?_⟩
    intro S r w clock pre
    obtain ⟨t,ran,ext,_⟩ := ok S r w clock pre
    exact ⟨t,(execute_iff lex parsed decls pre).mp ran,ext⟩

theorem continueAt {A : Type} {next : DateGetter.Program × DateExpr.Env → Code S A} {a : A}
    (first : Runs (machine r) (execute r clock body) w (p,env) t)
    (last : Runs (machine r) (next (p,env)) t a u) :
    Flow.VM.Trace (response r)
      (Flow.VM.start ((execute r clock body).bind next) w) (Flow.VM.start (.done a) u) :=
  Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨_,_,first.erase,last.erase⟩)

theorem realized (source : Source strict src) (clock : Clock) :
    ∃ header body r p env, ∃ w t : World Unit,
      src = script strict (header ++ body) ∧ Live r p.first.method w ∧
      Flow.VM.Trace (response r) (Flow.VM.start (execute r clock body) w)
        (Flow.VM.start (.done (p,env)) t) ∧ w.extendsHeap t := by
  obtain ⟨header,input,ts,p,env,same,_,_,_,_,all⟩ := source
  have live := DateRealm.Example.live p.first.method ()
  obtain ⟨t,run,ext,_⟩ := all Unit _ _ clock live
  exact ⟨header,input,_,p,env,_,t,same,live,Flow.VM.execution_iff.mpr run.erase,ext⟩

end JsProof.JSCert.Registered.ClockRead
