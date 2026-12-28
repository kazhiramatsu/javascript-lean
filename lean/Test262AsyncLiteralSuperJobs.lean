import Test262AsyncLiteralSuperEnter

/-!
The first reaction continues the async method and performs one assertion. The second invokes the correct arm of $DONE and fulfills the ignored then result. Even the failing comparison is delivered exactly once and leaves no unhandled rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncLiteralSuper
open Values (Text)
open AsyncEdge (Driver World Op)
open Async (Outcome)

inductive Task where
  | resume | report
  deriving DecidableEq

structure State where
  checks : List Bool := []
  reports : List Outcome := []
  deriving DecidableEq

def argument (s : Text) : Outcome := .fulfilled (.scalar (.text s))
def normal : Outcome := .fulfilled (.scalar .undef)
def outcome (ok : Bool) : Outcome := if ok then normal else .rejected (.testError 0)
def accepts (s expected : Text) := Harness.same (.text s) (.text expected)

def start (s : Text) : AsyncEdge.Transition Task State :=
  some ({},[.alloc,.alloc,.settle 1 (argument s),.on 1 .resume,.alloc,.on 0 .report])

def next (expected : Text) (_ : Nat) (state : State) :
    Async.Job Task → AsyncEdge.Transition Task State
  | (.resume,.fulfilled (.scalar (.text actual))) =>
    let yes := accepts actual expected
    some ({state with checks := state.checks ++ [yes]},[.settle 0 (outcome yes)])
  | (.report,r) => some ({state with reports := state.reports ++ [r]},[.settle 2 normal])
  | _ => none

def final (yes : Bool) : State := ⟨[yes],[outcome yes]⟩

def driver (s expected : Text) : Driver Task State :=
  ⟨start s,next expected,fun state => decide (state = final true)⟩

def history (s wanted : Text) : List (Async.Job Task) :=
  [(.resume,argument s),(.report,outcome (accepts s wanted))]

abbrev Queue := World Task State

structure Complete (s wanted : Text) (u v : Queue) : Prop where
  launch : (driver s wanted).launch = some u
  notInline : u.data = {}
  pending : u.tasks.lookup 0 = some (.pending [.report])
  first : u.tasks.queue = [(.resume,argument s)]
  jobs : Reactions.Runs (driver s wanted).engine u (history s wanted) v
  promise : v.tasks.lookup 0 = some (.settled (outcome (accepts s wanted)))
  result : v.tasks.lookup 2 = some (.settled normal)
  posted : v.data = final (accepts s wanted)
  handled : v.tasks.unhandled = []

def opening (s : Text) : Queue :=
  let initial : Async.State Task := {}
  let settled := initial.alloc.alloc.notify 1 [] (argument s)
  let waiting := settled.alloc.put 0 (.pending [.report])
  ⟨{},{waiting with queue := [(.resume,argument s)]}⟩

def posted (s : Text) (yes : Bool) : Queue :=
  let w := AsyncEdge.pop (opening s)
  ⟨⟨[yes],[]⟩,w.tasks.notify 0 [.report] (outcome yes)⟩

def closing (s : Text) (yes : Bool) : Queue :=
  let w := AsyncEdge.pop (posted s yes)
  ⟨final yes,w.tasks.notify 2 [] normal⟩

theorem complete (s wanted : Text) :
    ∃ u v, Complete s wanted u v := by
  let d := driver s wanted
  let yes := accepts s wanted
  have began : d.launch = some (opening s) := rfl
  have first : d.engine.handle (AsyncEdge.pop (opening s)) (.resume,argument s) =
      some (posted s yes) := by
    change AsyncEdge.send (AsyncEdge.pop (opening s)).tasks
      (some (State.mk [yes] [],[.settle 0 (outcome yes)])) = _
    unfold posted
    cases yes <;> rfl
  have second : d.engine.handle (AsyncEdge.pop (posted s yes)) (.report,outcome yes) =
      some (closing s yes) := by
    cases yes <;> rfl
  refine ⟨opening s,closing s yes,began,rfl,rfl,rfl,.next rfl first
    (.next (js := []) ?_ second (.idle ?_)),?_,?_,rfl,?_⟩
  · change (posted s yes).tasks.queue = [(.report,outcome yes)]
    cases yes <;> rfl
  · cases yes <;> rfl
  · change (closing s yes).tasks.lookup 0 = some (.settled (outcome yes))
    cases yes <;> rfl
  · cases yes <;> rfl
  · cases yes <;> rfl

theorem total (s wanted : Text) :
    AsyncEdge.Total (driver s wanted) 2 (final (accepts s wanted)) := by
  obtain ⟨u,v,r⟩ := complete s wanted
  exact ⟨u,r.launch,_,v,r.jobs,rfl,r.posted,r.handled⟩

theorem valid {s wanted : Text} :
    (driver s wanted).Passes ↔ s = wanted := by
  rw [(total s wanted).passes_iff]
  have eq : accepts s wanted = true ↔ s = wanted := by
    rw [accepts,Harness.same_iff,Values.Datum.text.injEq]
  rw [← eq]
  change decide (final (accepts s wanted) = final true) = true ↔ _
  cases accepts s wanted <;> decide

theorem failed {s wanted : Text} (wrong : s ≠ wanted) :
    ∃ u v, Complete s wanted u v ∧
      v.data.checks = [false] ∧ v.data.reports = [.rejected (.testError 0)] ∧
      v.tasks.unhandled = [] ∧ ¬ (driver s wanted).Passes := by
  obtain ⟨u,v,r⟩ := complete s wanted
  refine ⟨u,v,r,?_,?_,r.handled,fun ok => wrong (valid.mp ok)⟩
  all_goals
    rw [r.posted]
    have different : accepts s wanted = false := by
      cases yes : accepts s wanted with
      | false => rfl
      | true => exact False.elim (wrong (Values.Datum.text.inj ((Harness.same_iff _ _).mp yes)))
    rw [different]
    rfl

end JsProof.Test262.AsyncLiteralSuper
