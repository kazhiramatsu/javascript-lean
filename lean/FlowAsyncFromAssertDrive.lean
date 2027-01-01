import FlowAsyncFromAssertOps

/-! There are distinct carrier, comparison and resolver jobs. A
detached assertion cannot have an unguarded successor. Its own verdict
must still be delivered before the test may complete. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromAssertionComposition
open AsyncIteratorReject
open AsyncIteratorReject.Assertion (Handler World Extra Case Model Constructor unit)
open FromSyncComposition (settle link attach allocate on)
open Flow.Linear (effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test modify_eq)
variable {A B S : Type}

def follow (main assertion : Nat) (place : Assertion.Placement) (rest : List (Case A)) :
    Action A B S :=
  match place with
  | .detached => insist rest.isEmpty (settle main unit)
  | _ => on assertion main (.after rest)

def watch (main assertion subject : Nat) (c : Case A) (cs : List (Case A)) : Action A B S :=
  allocate.bind fun carrier =>
    (attach subject (.carrier carrier)).bind fun _ =>
      (link carrier (.observe subject c.expected)).bind fun checked =>
        (Flow.Linear.modify fun s => Assertion.establish s checked assertion).bind fun _ =>
          follow main assertion c.place cs

theorem watch_eq (main assertion subject : Nat) (c : Case A) (cs : List (Case A))
    (s : World A B S) :
    store (watch main assertion subject c cs) s =
      (do let (carrier,t) := Assertion.allocate s
          let u ← Assertion.attach t subject (.carrier carrier)
          let (checked,y) ← u.link carrier (.observe subject c.expected)
          let z := Assertion.establish y checked assertion
          match c.place with
          | .detached =>
            guard cs.isEmpty
            z.settle main unit
          | _ => Assertion.waitOn z assertion main (.after cs)) := by
  rw [watch,store_bind,FromSyncComposition.allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind,Assertion.allocate]
  rw [store_then,attach_eq]
  generalize Assertion.attach _ _ _ = joined
  cases joined with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_bind,FromSyncComposition.link_eq]
    cases t.link s.tasks.fresh (.observe subject c.expected) with
    | none => rfl
    | some p =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [store_then,modify_eq]
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases c.place with
      | detached =>
        rw [follow,store_test,FromSyncComposition.settle_eq]; rfl
      | _ => exact wait_eq _ _ _ _

variable {m : Model A B S} (ops : Ops m)

def drive (main : Nat) : List (Case A) → Action A B S
  | [] => settle main unit
  | c :: cs => (runCase ops c).bind fun ids => watch main ids.1 ids.2 c cs

theorem drive_eq (main : Nat) (cs : List (Case A)) (s : World A B S) :
    store (drive ops main cs) s = Assertion.drive m s main cs := by
  cases cs with
  | nil => exact FromSyncComposition.settle_eq _ _ _
  | cons c cs =>
    rw [drive,store_bind,runCase_eq,Assertion.drive]
    rcases Assertion.runCase m s c with _|⟨a,b,t⟩
    · rfl
    · exact watch_eq _ _ _ _ _ _

theorem detached {s t : World A B S} {c : Case A} {cs main}
    (place : c.place = .detached)
    (run : Flow.Runs Flow.Linear.machine (drive ops main (c :: cs)) s () t) :
    cs = [] :=
  Assertion.detached_last place ((drive_eq ops _ _ s).symm.trans (Flow.Linear.store_iff.mp run))

def initial (m : Model A B S) : World A B S := {extra := {state := m.initial}}

def start (cs : List (Case A)) : Action A B S :=
  allocate.bind fun main => (drive ops main cs).bind fun _ => attach main .report

theorem start_eq (cs : List (Case A)) :
    store (start ops cs) (initial m) = Assertion.start m cs := by
  rw [start,store_bind,FromSyncComposition.allocate_eq,Assertion.start]
  dsimp only [initial,Assertion.allocate,Option.bind_eq_bind,Option.bind]
  rw [store_then,drive_eq]
  generalize Assertion.drive _ _ _ cs = started
  cases started with
  | none => rfl
  | some t => exact attach_eq _ _ _

end JsProof.Test262.FromAssertionComposition
