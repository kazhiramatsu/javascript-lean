import FlowDynamicArgumentPrepare
import FlowDynamicArgumentLoad

/-!
Capability allocation precedes ToString. Only after successful
conversion, exact graph matching and observer registration can the
isolated module run. Restore the live environment for each export read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicArgumentComposition
open DynamicArgument
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (Code effect fetch insist machine expansion isolate)
open Flow (Runs)

def suspend (dep : Modules.File) (raw : Operand) (cap : Nat) : Code Context Unit :=
  (query fun c : Context => toSpecifier c.env raw).bind fun text =>
    insist (decide (Modules.Parse.ascii text = some dep.name)) <|
      (jobs.lift id (listen cap)).bind fun _ =>
        .read fun c => insist (paused c.jobs.pool cap) (.done ())

theorem suspend_eq (dep : Modules.File) (raw : Operand) (cap : Nat) (s : Context) :
    effect (suspend dep raw cap) s = (do
      let text ← toSpecifier s.env raw
      guard (decide (Modules.Parse.ascii text = some dep.name))
      let subscribed ← waitFor s.jobs cap
      guard (paused subscribed.pool cap)
      return ((),{s with jobs := subscribed})) := by
  rw [suspend,after_query]
  rcases toSpecifier s.env raw with _|text
  · rfl
  · dsimp only [Bind.bind,Option.bind]
    cases decide (Modules.Parse.ascii text = some dep.name) with
    | false => rfl
    | true =>
      change effect ((jobs.lift id (listen cap)).bind _) s = _
      rw [Flow.Linear.sequence,Flow.Linear.lift_eq,listen_eq]
      change (Option.map _ (Option.map _ (waitFor s.jobs cap)) >>= _) = _
      rcases waitFor s.jobs cap with _|sub
      · rfl
      · change effect (insist (paused sub.pool cap) (.done ())) (Context.mk s.env sub) =
          (guard (paused sub.pool cap) >>= fun _ => some ((),Context.mk s.env sub))
        cases paused sub.pool cap <;> rfl

theorem sent {dep : Modules.File} {raw : Operand} {cap : Nat} {s t : Context}
    (run : Runs machine (suspend dep raw cap) s () t) :
    t.env = s.env ∧ t.jobs.pool.queue = [] ∧
    t.jobs.pool.lookup cap = some (.pending [.resumeNamespace]) ∧
    ∃ h text, Objects.Conversion.Exotic.Converts (ops s.env raw) 0 (projection s.env raw)
      (some .string) (primitive raw) (.normal (.primitive (.text text)),h) ∧
      Modules.Parse.ascii text = some dep.name := by
  rw [Flow.Linear.runs_iff,suspend_eq] at run
  obtain ⟨text,str,run⟩ := Objects.Assign.bind_some_iff.mp run
  obtain ⟨_,name,run⟩ := Objects.Assign.bind_some_iff.mp run
  obtain ⟨sub,_,run⟩ := Objects.Assign.bind_some_iff.mp run
  obtain ⟨_,idle,run⟩ := Objects.Assign.bind_some_iff.mp run
  cases run
  obtain ⟨h,conversion⟩ := converted str
  have registered := waiting (guard_ok idle)
  exact ⟨rfl,registered.1,registered.2,h,text,conversion,of_decide_eq_true (guard_ok name)⟩

def compareExports (ns : Namespace) (seg : Segment) : Code Context Unit :=
  (isolate ns.slots (read ns seg.first)).bind fun _ =>
    (isolate ns.slots (read ns seg.second)).bind fun _ => .done ()

theorem compare_eq (ns : Namespace) (seg : Segment) (s : Context) :
    effect (compareExports ns seg) s =
      (guard (seg.first.agrees ns && seg.second.agrees ns) >>= fun _ => some ((),s)) := by
  rw [compareExports,Flow.Linear.sequence,Flow.Linear.isolate_eq,read_eq]
  cases seg.first.agrees ns with
  | false => rfl
  | true =>
    change effect ((isolate ns.slots (read ns seg.second)).bind _) s = _
    rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,read_eq]
    cases seg.second.agrees ns <;> rfl

def respond (caller : String) (dep : Modules.File) (seg : Segment) (cap : Nat) :
    Code Context Unit :=
  (dependency caller dep).bind fun ns =>
    (jobs.lift id (fulfill cap)).bind fun _ => compareExports ns seg

theorem respond_eq (caller : String) (dep : Modules.File) (seg : Segment) (cap : Nat)
    (s : Context) : effect (respond caller dep seg cap) s = (do
      let ns ← load caller dep
      let resumed ← deliver s.jobs cap
      guard (seg.first.agrees ns && seg.second.agrees ns)
      return ((),{s with jobs := resumed})) := by
  rw [respond,Flow.Linear.sequence,dependency_eq]
  rcases load caller dep with _|ns
  · rfl
  · dsimp only [Option.map,Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,Flow.Linear.lift_eq,fulfill_eq]
    change (Option.map _ (Option.map _ (deliver s.jobs cap)) >>= _) = _
    rcases deliver s.jobs cap with _|resumed
    · rfl
    · exact compare_eq ns seg {s with jobs := resumed}

end JsProof.Test262.DynamicArgumentComposition
