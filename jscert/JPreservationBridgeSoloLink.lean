import JPreservationBridgeSoloInitial
import JPreservationBridgeSoloRun
import JPreservationBridgeSoloRead

/-!
Relate two levels of observation. An empty slot is distinct from the
value undefined, even when direct eval exposes the same result.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)

open JsProof.Test262.Completions (Assertion Observation World)
open JsProof.Test262.Completions.Flow (driver)

variable {cfg : Input} {strict : Bool} {prior : Constant} {p : Construct}
    {a : Assertion} {obs : Observation} {w t : World}
    {tests : List Assertion} {events : List Observation} {source : String}

variable {q : Solo}

theorem Solo.compare (q : Solo) (bridge : Projects (Execution.Derives cfg))
    {file : Prog} {o : Out} {depth rounds : Nat}
    {s u : Completions.State} {c : Completions.Completion}
    (same : file.val = q.program strict)
    (old : Execution.Derives cfg (.javascript file o))
    (current : q.flow.run depth rounds s = some (c,u)) :
    u = q.after s ∧ o.val.atN 0 = q.initialPost ∧ observe (o.val.atN 1) = scalar c.asValue ∧
      (o.val.atN 1 = encode c ↔ q.old.isSome = q.current.isSome) := by
  obtain ⟨rfl,after⟩ := q.modern_result current
  rw [(q.legacy_iff bridge same).mp old]
  exact ⟨after,rfl,q.observed,q.slot_iff⟩

structure SoloPairing (cfg : Input) (strict : Bool) (a : Assertion) (obs : Observation)
    (q : Solo) (file : Prog) (o : Out) : Prop where
  text : SharedSolo strict a.text q
  legacy : LegacySolo cfg q strict file o
  modern : obs.raw = ⟨.normal,q.current⟩
  actual : obs.actual = q.current.getD .undef
  expected : (q.current.getD .undef).datum = a.expected.datum
  events : obs.events = q.events
  message : obs.message = a.message.success
  internal : o.val.atN 1 = encode obs.raw ↔ q.old.isSome = q.current.isSome
  agreement : observe (o.val.atN 1) = scalar a.expected

theorem solo_paired (bridge : Projects (Execution.Derives cfg))
    (step : Completions.Step (driver false) strict w a obs t)
    (same : SharedSolo strict a.text q) :
    ∃ file o, SoloPairing cfg strict a obs q file o := by
  obtain ⟨file,o,legacy⟩ := q.legacy_run bridge strict
  obtain ⟨ts,scan,labels,parsed⟩ := same
  obtain ⟨tokens,view,s,lex,read,run,seen,_⟩ := step.computation
  have tok := Option.some.inj (lex.symm.trans scan)
  subst tokens
  have script := Option.some.inj (read.symm.trans parsed)
  subst view
  have raw := (q.modern_result (d := 24) (r := 8)
    (s := (w.publish a.sink .undef).enter strict false) run).1
  obtain ⟨post,_,out,slots⟩ := q.compare bridge (depth := 24) (rounds := 8)
    (s := (w.publish a.sink .undef).enter strict false) legacy.same legacy.executed run
  have eq : obs.actual = q.current.getD .undef := by rw [step.value,raw]; rfl
  have expected := step.agrees
  rw [eq] at expected
  have log := congrArg Observation.events seen
  change obs.events = s.log at log
  rw [post] at log
  refine ⟨file,o,⟨ts,scan,labels,parsed⟩,legacy,raw,eq,expected,log,step.message,slots,?_⟩
  rw [out,raw]
  exact (same_scalar _ _).mpr expected

end JsProof.JSCert.Typed.Invariant.Script.Comparison
