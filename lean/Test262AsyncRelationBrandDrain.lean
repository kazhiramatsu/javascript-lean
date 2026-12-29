import Test262AsyncRelationBrandJobs

/-!
Every tag is checked against the current head. Equivalence to an arbitrary history terminating in an empty queue gives the exact number of jobs and replay with any larger budget. All eight promises, including the ignored then result created during assimilation, must be fulfilled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncRelationBrand
open AsyncPrivateCall (Role Task Stage undef)
open Reactions

def sequence : List Stage :=
  [.unwrap .first,.compare .first,.unwrap .second,.assimilate,.forward,.compare .second,.report]

def stages (js : List (Async.Job Task)) := js.map (fun j => j.1.stage)

def drain (p : Program) (w : World) : List Stage → Option World
  | [] => if w.tasks.queue = [] then some w else none
  | k::ks => do
    let j::_ := w.tasks.queue | none
    guard (j.1.stage = k)
    drain p (← handle p (AsyncEdge.pop w) j) ks

theorem forward {p w v ks} (ok : drain p w ks = some v) :
    ∃ js, Runs (engine p) w js v ∧ stages js = ks := by
  induction ks generalizing w with
  | nil =>
    rw [drain] at ok
    split at ok
    next empty => cases ok; exact ⟨[],.idle empty,rfl⟩
    next => cases ok
  | cons k ks ih =>
    rw [drain] at ok
    cases q : w.tasks.queue with
    | nil => rw [q] at ok; cases ok
    | cons j rest =>
      rw [q] at ok
      obtain ⟨_,same,ok⟩ := AsyncEdge.bind_some ok
      obtain ⟨u,act,ok⟩ := AsyncEdge.bind_some ok
      obtain ⟨js,steps,eq⟩ := ih ok
      refine ⟨j::js,.next q act steps,?_⟩
      change j.1.stage :: stages js = _
      rw [eq,AsyncEdge.guard_true same]

theorem reverse {p w v js} (ok : Runs (engine p) w js v) :
    drain p w (stages js) = some v := by
  induction ok with
  | @idle s empty =>
    change s.tasks.queue = [] at empty
    rw [show stages [] = [] from rfl,drain,ite_eq_left empty]
  | @next s t u j js history q act _ ih =>
    change s.tasks.queue = _ at q
    change handle p (AsyncEdge.pop s) j = some t at act
    change drain p s (j.1.stage::stages history) = _
    rw [drain,q]
    refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,
      Objects.Assign.bind_some_iff.mpr ⟨_,act,ih⟩⟩
    rw [guard,ite_eq_left rfl]
    rfl

theorem drain_iff {p w ks v} : drain p w ks = some v ↔
    ∃ js, Runs (engine p) w js v ∧ stages js = ks := by
  exact ⟨forward,by rintro ⟨_,r,rfl⟩; exact reverse r⟩

theorem budget {p w js v} (r : Runs (engine p) w js v) (eq : stages js = sequence) (n : Nat) :
    (∃ u, (engine p).run w n = some u) ↔ 7 ≤ n := by
  have len := congrArg List.length eq
  rw [stages,List.length_map] at len
  rw [r.budget,len]
  exact Iff.rfl

def clean (p : Program) (v : World) : Prop :=
  v.data.checks = [p.firstExpected,p.secondExpected] ∧ v.data.reports = [undef] ∧
    v.tasks.fresh = 8 ∧ v.tasks.unhandled = [] ∧ AsyncPrivateCall.resolved v.tasks 8 = true

instance (p : Program) (v : World) : Decidable (clean p v) := by
  unfold clean
  infer_instance

theorem fulfilled {p v} (valid : clean p v) (id : Nat) (lt : id < v.tasks.fresh) :
    ∃ x, v.tasks.lookup id = some (.settled (.fulfilled x)) := by
  rw [valid.2.2.1] at lt
  exact AsyncPrivateCall.all_resolved valid.2.2.2.2 _ lt

end JsProof.Test262.AsyncRelationBrand
