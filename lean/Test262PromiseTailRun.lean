import Test262PromiseTailSegment

/-!
The certificate checks labels against the next actual job and requires a drained queue. Each accepted history supplies an exact minimum fuel theorem for the independent generic FIFO engine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTail
open PromiseMethod (Job)
open Async (bind_some)

inductive Step where
  | cleanup (dest : Nat)
  | assimilate (dest src : Nat)
  | forward (dest other : Nat)
  | restore (dest : Nat)
  | sibling (dest : Nat)
  | absent
  deriving Repr, DecidableEq

def label (j : Job) : Step :=
  match decode j with
  | some (.cleanup cap _) => .cleanup cap.dest
  | some (.assimilate dest src) => .assimilate dest src
  | some (.sibling cap _) => .sibling cap.dest
  | some (.native (.forward cap child,_)) => .forward cap.dest child.dest
  | some (.native (.restore cap _,_)) => .restore cap.dest
  | _ => .absent

def File.order : File → List Step
  | .cleanup .. => [.cleanup 1, .assimilate 3 2, .assimilate 1 4, .forward 3 5,
      .restore 4, .forward 1 6]
  | .siblings .. => [.sibling 1, .sibling 2]

def walk (e : Reactions.Engine State Job) (s : State) : List Step → Option State
  | [] => if (e.queue s).isEmpty then some s else none
  | k :: rest => do
    let j :: _ := e.queue s | none
    guard (label j = k)
    walk e (← e.handle (e.pop s) j) rest

theorem walk_iff {e : Reactions.Engine State Job} {s t : State} {ks : List Step} :
    walk e s ks = some t ↔ ∃ jobs, Reactions.Runs e s jobs t ∧ jobs.map label = ks := by
  constructor
  · intro h
    induction ks generalizing s with
    | nil =>
      rw [walk] at h
      cases q : e.queue s with
      | nil =>
        rw [q] at h
        cases h
        exact ⟨[],.idle q,rfl⟩
      | cons j js => rw [q] at h; cases h
    | cons k ks ih =>
      rw [walk] at h
      cases q : e.queue s with
      | nil => rw [q] at h; cases h
      | cons j js =>
        rw [q] at h
        by_cases eq : label j = k
        · subst k
          obtain ⟨_,_,h⟩ := bind_some h
          obtain ⟨_,step,h⟩ := bind_some h
          obtain ⟨jobs,tail,labels⟩ := ih h
          exact ⟨_,.next q step tail,by rw [List.map_cons,labels]⟩
        · have impossible : guard (label j = k) = (none : Option Unit) := by
            unfold guard
            rw [ite_eq_right eq]
            rfl
          obtain ⟨_,checked,_⟩ := bind_some h
          rw [impossible] at checked
          cases checked
  · rintro ⟨jobs,run,rfl⟩
    induction run with
    | idle q => rw [List.map_nil,walk,q]; rfl
    | next q action _ ih =>
      rw [List.map_cons,walk,q]
      have yes (k : Step) : guard (k = k) = some () := by
        unfold guard
        rw [ite_eq_left rfl]
        rfl
      dsimp only
      rw [yes,action]
      exact ih

def File.run (f : File) : Option State := do
  walk f.engine (← f.launch) f.order

def File.Execution (f : File) (t : State) :=
  ∃ s jobs, f.launch = some s ∧ Reactions.Runs f.engine s jobs t ∧ jobs.map label = f.order

theorem File.run_iff {f : File} {t : State} : f.run = some t ↔ f.Execution t := by
  constructor
  · intro h
    obtain ⟨s,launch,h⟩ := bind_some h
    obtain ⟨jobs,r,events⟩ := walk_iff.mp h
    exact ⟨s,jobs,launch,r,events⟩
  · rintro ⟨s,jobs,launch,r,events⟩
    rw [run,launch]
    exact walk_iff.mpr ⟨jobs,r,events⟩

theorem File.Execution.unique {f : File} {t u : State}
    (a : f.Execution t) (b : f.Execution u) : t = u :=
  Option.some.inj ((File.run_iff.mpr a).symm.trans (File.run_iff.mpr b))

theorem File.Execution.budget {f : File} {t s : State}
    (run : f.Execution t) (launch : f.launch = some s) (n : Nat) :
    (∃ u, f.engine.run s n = some u) ↔ f.order.length ≤ n := by
  obtain ⟨_,jobs,first,r,steps⟩ := run
  rw [launch] at first
  cases first
  rw [← steps,List.length_map]
  exact r.budget n

end JsProof.Test262.PromiseTail
