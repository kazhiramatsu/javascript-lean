import Test262ChainAwaitJobs

/-!
The first await always schedules exactly one pending resumption and has no synchronous comparison. All later transitions preserve the heap carried by the continuation. Exact accepted histories include the order of reactions, an empty queue and no unhandled rejection. A rejected undefined cannot be mistaken for a successful handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainAwait
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open AsyncEdge (Op World Driver Execution Transition)

theorem closes (d : Data) (e : Skipped) :
    close d (some e) =
    some (note d .undef e.expected,[.settle 0
      (if Harness.same .undef e.expected then Async.unitResult else mismatch)]) := by
  rw [close,dead_unchanged]
  rfl

theorem resume_error (fresh : Nat) (d : Data) (k lhs rest ending reason) :
    react fresh d (.resume k lhs rest ending,.rejected reason) =
      some (d,[.settle 0 (.rejected reason)]) := rfl

theorem return_start (x : Nat) (expected : Datum) :
    ∃ s, (driver (.receiver x expected)).launch = some s ∧ s.data.answers = [] ∧
      s.tasks.queue = [(.leave,.fulfilled (.scalar (.number (.ofNat x))))] ∧
      s.tasks.lookup 1 = some (.pending [.verify expected]) ∧
      s.tasks.lookup 2 = some (.pending [.report true]) ∧
      s.tasks.lookup 3 = some (.pending []) := by
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem helper_start {p : Checks} {k v h token}
    (began : beginExpr (initial p.hasFn) p.first.site = some (k,v,h))
    (wrap : encode h v = some token) :
    ∃ s, (driver (.helper p)).launch = some s ∧
      s.data.heap = h ∧ s.data.answers = [] ∧
      s.tasks.queue = [(.resume k p.first.expected p.rest p.ending,.fulfilled token)] ∧
      s.tasks.lookup 0 = some (.pending [.report false]) ∧
      s.tasks.lookup 2 = some (.pending []) := by
  have tokenEq : (Async.Outcome.fulfilled token).supported = true := by
    cases v with
    | primitive d => cases wrap; rfl
    | object i =>
      have eq := (no_adoption wrap).1
      cases eq; rfl
    | symbol => cases wrap
  have initialBlock : block 1 {heap := initial p.hasFn} p.first p.rest p.ending =
      some ({heap := h},[.alloc,.settle 1 (.fulfilled token),
        .on 1 (.resume k p.first.expected p.rest p.ending)]) :=
    repack began (repack wrap rfl)
  have startEq : start (.helper p) = some ({heap := h},[.alloc,.alloc,.settle 1 (.fulfilled token),
      .on 1 (.resume k p.first.expected p.rest p.ending),.alloc,.on 0 (.report false)]) :=
    repack initialBlock rfl
  rw [Driver.launch,driver]
  dsimp only
  rw [startEq]
  cases token with
  | promise => cases tokenEq
  | _ => exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rejected_report {fresh d plain reason u cmds}
    (sent : react fresh d (.report plain,.rejected reason) = some (u,cmds)) :
    u.failed = true ∧ u.reports = d.reports ++ [[reason]] ∧
      ∀ p : Program, ¬p.post u := by
  cases sent
  have failure : (d.failed || true) = true := by cases d.failed <;> rfl
  exact ⟨failure,rfl,fun _ h => Bool.noConfusion (failure.symm.trans h.1)⟩

variable {p : Program} {s t : State} {jobs : List (Async.Job Tag)}

theorem path_eq (ok : Execution (driver p) s jobs t) : t.data.path = jobs.map mark := by
  apply (ok.post (fun _ => True) Data.path mark _ _).2
  · intro d actions initial
    obtain ⟨⟨_,_⟩,_,eq⟩ := Objects.Assign.map_some initial
    cases eq
    exact ⟨trivial,rfl⟩
  · intro fresh d j e actions step _
    obtain ⟨⟨_,_⟩,_,eq⟩ := Objects.Assign.map_some step
    cases eq
    exact ⟨trivial,rfl⟩

theorem trace (ok : Execution (driver p) s jobs t) :
    p.post t.data ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
      jobs.map mark = p.phases ∧
      ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added := by
  have post : p.post t.data := of_decide_eq_true ok.accepted.1
  exact ⟨post,ok.steps.empty,ok.accepted.2,(path_eq ok).symm.trans post.2.2.1,ok.queue⟩

theorem exact_budget (ok : Execution (driver p) s jobs t) (n : Nat) :
    (driver p).run n = some t ↔ p.phases.length ≤ n := by
  rw [ok.replay,← (trace ok).2.2.2.1,List.length_map]

theorem check_iff (p : Program) : check p = true ↔ (driver p).Passes := by
  refine ⟨fun ok => Driver.checked ok,?_⟩
  rintro ⟨s,jobs,t,ok⟩
  rw [check,Driver.check,(exact_budget ok _).mpr (Nat.le_refl _),Option.any_some]
  exact decide_eq_true ok.accepted

end JsProof.Test262.ChainAwait
