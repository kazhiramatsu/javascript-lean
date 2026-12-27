import Test262ModuleAsyncEval

/-!
Independent conditions for async Modules. The module body must
complete normally, its execution capability must deliver its own
result, and the end of the job queue must satisfy the host checks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAsync
open Values

open Objects

-- Separate the host and the module. A sole success signal does not
-- excuse an exception from the module or an abandoned rejection.
structure Accepted (s : World) : Prop where
  quiet : s.engine.queue = []
  handled : s.engine.unhandled = []
  delivered : s.delivered = [normal]
  reported : s.reports = [false]
  observed : s.failures = 0

def accepted (s : World) :=
  s.engine.queue.isEmpty && s.engine.unhandled.isEmpty &&
  decide (s.delivered = [normal]) && decide (s.reports = [false]) &&
  decide (s.failures = 0)

theorem accepted_iff (s) : accepted s = true ↔ Accepted s := by
  simp only [accepted,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨a,b,c,d,e⟩,
    fun h => ⟨⟨⟨⟨h.quiet,h.handled⟩,h.delivered⟩,h.reported⟩,h.observed⟩⟩

def finish (s : World) : Option World := do
  let some (.pending [.moduleDone]) := s.engine.lookup 0 | none
  guard s.delivered.isEmpty
  let t ← settle s 0 normal
  let (none,last) ← pump 128 t | none
  return last

structure Delivered (s last : World) : Prop where
  waiting : s.engine.lookup 0 = some (.pending [.moduleDone])
  fresh : s.delivered = []
  observed : ∃ t, settle s 0 normal = some t ∧
    t.engine.queue = s.engine.queue ++ [(.moduleDone,normal)] ∧ Runs t none last

theorem finished {s last} (ok : finish s = some last) : Delivered s last := by
  unfold finish at ok
  split at ok
  next found =>
    obtain ⟨_,allowed,h⟩ := Assign.bind_some_iff.mp ok
    have empty : s.delivered = [] := by
      cases eq : s.delivered with
      | nil => rfl
      | cons =>
        rw [eq] at allowed
        contradiction
    obtain ⟨t,settled,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨⟨out,w⟩,ran,h⟩ := Assign.bind_some_iff.mp h
    cases out with
    | some => contradiction
    | none =>
      change some w = some last at h
      cases h
      refine ⟨found,empty,t,settled,?_,pump_sound ran⟩
      unfold settle at settled
      rw [Async.State.settle_pending found normal rfl] at settled
      cases settled
      rfl
  next => contradiction

def execute (p : Program) : Option World := do
  guard p.valid
  let (.fulfilled _,before) ← run p (initial (p.collect {})) | none
  finish before

def check (p : Program) : Bool :=
  match execute p with
  | none => false
  | some s => accepted s

structure Success (p : Program) (before last : World) : Prop where
  valid : p.valid = true
  body : ∃ v, run p (initial (p.collect {})) = some (.fulfilled v,before)
  delivery : Delivered before last
  host : Accepted last

theorem success {p} (ok : check p = true) : ∃ before last, Success p before last := by
  unfold check at ok
  cases runEq : execute p with
  | none => rw [runEq] at ok; contradiction
  | some last =>
    rw [runEq] at ok
    unfold execute at runEq
    obtain ⟨_,guarded,runEq⟩ := Assign.bind_some_iff.mp runEq
    have valid : p.valid = true := by
      cases v : p.valid with
      | true => rfl
      | false => rw [v] at guarded; contradiction
    obtain ⟨⟨out,before⟩,body,final⟩ := Assign.bind_some_iff.mp runEq
    cases out with
    | rejected _ => contradiction
    | fulfilled v =>
      exact ⟨before,last,valid,⟨v,body⟩,finished final,(accepted_iff last).mp ok⟩

theorem Success.unique {p a b u v} (x : Success p a b) (y : Success p u v) :
    a = u ∧ b = v := by
  obtain ⟨_,hx⟩ := x.body
  obtain ⟨_,hy⟩ := y.body
  have same := (Prod.mk.inj (Option.some.inj (hx.symm.trans hy))).2
  subst u
  obtain ⟨t,ax,_,px⟩ := x.delivery.observed
  obtain ⟨w,ay,_,py⟩ := y.delivery.observed
  have eq := Option.some.inj (ax.symm.trans ay)
  subst w
  exact ⟨rfl,(px.unique py).2⟩

def Pass (source : String) : Prop :=
  ∃ header body ts p before last,
    source = header ++ body ∧ headerOK header = true ∧ lexAll body = .ok ts ∧
    Read.Scanned false (bytes body) ts ∧ parse ts = some p ∧ Success p before last

theorem pass {source header body : String} {ts : Tokens} {p : Program}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p) (evaluation : check p = true) :
    Pass source := by
  obtain ⟨before,last,ok⟩ := success evaluation
  exact ⟨header,body,ts,p,before,last,bind,comment,lex,full_source lex,parsed,ok⟩

end JsProof.Test262.ModuleAsync
