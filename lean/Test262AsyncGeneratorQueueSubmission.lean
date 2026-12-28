import Test262AsyncGeneratorQueue
import Test262AsyncEdgeComplete
import Test262PromiseSpecTheorems

/-!
Submission and scheduling rules for async generator clients. The generator body interpreter supplies the current continuation or response.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorQueue
open Async (Outcome unitResult)

/-- Only a scalar await allocates a new native promise here. The
external resolver and a completed response preserve the next free id. -/
abbrev Effects := List (AsyncEdge.Op Tag)

inductive Emission (fresh id : Nat) : Command → Nat → Effects → Prop
  | answer (c r) : Emission fresh id (.answer c r) fresh [.settle id (r.result id)]
  | saved (k) : Emission fresh id (.pause .external k) fresh [.on 0 (.resume id)]
  | scalar (v k) : Emission fresh id (.pause (.scalar v) k) (fresh+1)
      [.alloc,.settle fresh (.fulfilled (.scalar v)),.on fresh (.resume id)]

theorem emitted (cmd : Command) (f id : Nat) : Emission f id cmd (cmd.next f) (cmd.ops f id) := by
  cases cmd with
  | answer => exact .answer _ _
  | pause src k =>
    cases src with
    | external => exact .saved _
    | scalar => exact .scalar _ _

theorem Emission.result {f id cmd child ops} (h : Emission f id cmd child ops) :
    cmd.next f = child ∧ cmd.ops f id = ops := by cases h <;> exact ⟨rfl,rfl⟩

/-- A new call installs its two subscriptions before it can invoke
a stored resolver. A new observer contributes one unreported reply. -/
inductive Submission (fresh : Nat) (cursor : Cursor) (s : Trace) :
    List Link → Actor → Effects → Prop
  | idle : Submission fresh cursor s [] ⟨.idle cursor,s⟩ []
  | issue {l rest child effects t} :
      beginRequest fresh cursor l.request = t →
      Emission (fresh+1) fresh t.command child effects →
      Submission fresh cursor s (l :: rest)
        ⟨.active fresh l rest t.command,{s with pending := s.pending+1,caught := s.caught ++ t.caught.toList}⟩
        (.alloc :: (effects ++ [.alloc,.on fresh (.client fresh child),.alloc,
          .on child (.finish (child+1) rest.isEmpty)] ++ release l.resolve))

variable {f id : Nat} {s : Trace} {cursor : Cursor} {links : List Link} {a : Actor} {ops : Effects}

theorem submit_iff :
    submit f cursor s links = (a,ops) ↔ Submission f cursor s links a ops := by
  constructor
  · intro h
    cases links with
    | nil => cases h; exact .idle
    | cons l rest =>
      rw [submit] at h
      cases h
      unfold listeners
      rw [← List.append_assoc]
      exact .issue rfl (emitted _ _ _)
  · intro h
    cases h with
    | idle => rfl
    | issue eq actions =>
      cases eq
      obtain ⟨rfl,rfl⟩ := actions.result
      rw [submit]
      dsimp only
      unfold listeners
      rw [List.append_assoc]
      rfl

inductive Initial (p : Program) : Actor → Effects → Prop
  | localOnly {actor effects} : p.setup.promise = .none →
      Submission 0 (.start p.body) {} p.links actor effects → Initial p actor effects
  | shared {actor effects} : p.setup.promise ≠ .none →
      Submission 1 (.start p.body) {} p.links actor effects → Initial p actor (.alloc :: effects)

theorem initial_iff {p : Program} : p.launch = (a,ops) ↔ Initial p a ops := by
  unfold Program.launch
  constructor
  · intro h
    cases eq : p.setup.promise with
    | none => rw [eq] at h; exact .localOnly eq (submit_iff.mp h)
    | pending | resolver =>
      rw [eq] at h
      cases h
      exact .shared (by rw [eq]; intro e; cases e) (submit_iff.mp rfl)
  · intro h
    cases h with
    | localOnly eq run => rw [eq]; exact submit_iff.mpr run
    | shared ne run =>
      cases eq : p.setup.promise with
      | none => exact False.elim (ne eq)
      | pending | resolver => rw [submit_iff.mpr run]

end JsProof.Test262.AsyncGeneratorQueue
