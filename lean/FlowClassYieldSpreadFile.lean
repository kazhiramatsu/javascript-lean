import FlowClassYieldSpreadSetup

/-! Equivalence for both the ordinary and compareArray registrations.
    The final VM store retains the actual result objects, private slots,
    array identities and all state changes from each resumed segment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)
open Flow.Linear (Code Cell emit effect machine sequence fetch insist lookup test
  isolate isolate_eq)
open Flow.VM (Trace start)
open Flow.Linear (expansion)

def session (p : Program) : Code State (List Event) :=
  (observe p.before).bind fun before =>
  launch.bind fun _ =>
  (drive p.commands).bind fun events =>
  .read fun s => insist (s.status.reached && events.any Event.assertion)
    (.done (before ++ events))

def compile (p : Program) : Code Data (List Event × State) :=
  (prepare p).bind fun ready =>
  (isolate ready (session p)).bind fun result =>
  .write result.2.data (.done result)

theorem compile_effect (p) :
    effect (compile p) {} = p.run.map fun result => (result,result.2.data) := by
  rw [compile,sequence,prepare_effect,Program.run]
  cases p.prepare with
  | none => rfl
  | some ready =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [sequence,isolate_eq,session,sequence,observe_effect]
    cases pre ready p.before with
    | none => rfl
    | some before =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [sequence,launch_effect]
      cases ready.launch with
      | none => rfl
      | some started =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
        rw [sequence,drive_effect]
        cases execute started p.commands with
        | none => rfl
        | some out =>
          rcases out with ⟨events,s⟩
          dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
          cases (s.status.reached && events.any Event.assertion) <;> rfl

def Executed (p : Program) (out : Action) (d : Data) : Prop :=
  Trace expansion (start (compile p) {}) (start (.done out) d)

theorem executed_iff {p out d} :
    Executed p out d ↔ Evaluated p out ∧ d = out.2.data := by
  rw [Executed,Flow.Linear.trace_iff,compile_effect,← run_iff]
  cases p.run with
  | none => exact ⟨(fun h => nomatch h),(fun h => nomatch h.1)⟩
  | some r =>
    constructor
    · intro h
      cases h
      exact ⟨rfl,rfl⟩
    · rintro ⟨h,rfl⟩
      cases h
      rfl

theorem evaluated_iff {p out} :
    Executed p out out.2.data ↔ Evaluated p out :=
  executed_iff.trans ⟨And.left,fun h => ⟨h,rfl⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.valid = true ∧ ∃ out, Executed p out out.2.data

theorem pass_iff {strict effective} :
    Pass strict effective ↔ YieldSpread.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,lex,read,valid,out,ran⟩
    exact ⟨ts,p,lex,read,valid,out,evaluated_iff.mp ran⟩
  · rintro ⟨ts,p,lex,read,valid,out,ran⟩
    exact ⟨ts,p,lex,read,valid,out,evaluated_iff.mpr ran⟩

end JsProof.Test262.YieldSpread.YieldFlow
