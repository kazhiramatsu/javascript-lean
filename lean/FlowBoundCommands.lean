import FlowObjectAccept
import FlowSeries
import Test262BoundSurface

/-! A query is a machine request. A successful assignment, a successful
definition, and a thrown restricted-property access require different
exits. A right-hand-side object allocation survives a throwing write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundCommands
open BoundSurface
open Objects.BoundProperties (Restricted)
open Flow.ObjectEffect (require require_iff)
open Objects (Outcome)

abbrev Code (A : Type) := Flow.Plan BoundSurface.Store Query V A

def expand (q : Query) : Code V :=
  .action (fun h => (query h q).map (fun v => (v,h))) "unsupported bound property observation"

def system := Flow.plain expand

def expect (op : BoundSurface.Store → Option (Outcome Extra A))
    [DecidableEq (Objects.Completion A)] (out : Objects.Completion A) : Code Unit :=
  (Flow.ObjectEffect.lift op).bind fun c => require (decide (c = out))

def put (i : Nat) (k : Objects.Key) (v : V) (answer : Objects.Completion Bool) : Code Unit :=
  expect (fun h => Objects.set invoke h i k v (.object i) h.nodes.length) answer

def denied (k : Restricted) : Access → Code Unit
  | .read => expect (fun h => Objects.get invoke h wrapper k.key (.object wrapper) h.nodes.length)
      .typeError
  | .write d => put wrapper k.key (.primitive d) .typeError
  | .writeObject => .read fun h =>
    let (i,t) := h.allocate {prototype := some root}
    .write t (put wrapper k.key (.object i) .typeError)

def event : Event → Code Unit
  | .assign s k d => put s.id (.string k) (.primitive d) (.normal true)
  | .define s k fields => expect (fun h => define h s k fields) (.normal (.object s.id))
  | .save x q => Flow.Plan.request q fun v => .read fun h => .write (save h x v) (.done ())
  | .compare a b => Flow.Plan.request a fun x =>
    .request b fun y => require (Test262.Properties.same x y)
  | .denied k op => denied k op

variable {h t : BoundSurface.Store} {q : Query} {v : V}
  {k : Objects.Key} {i : Nat} {out : Objects.Completion Bool}

theorem expect_iff {op : BoundSurface.Store → Option (Outcome Extra A)}
    [DecidableEq (Objects.Completion A)] {e : Objects.Completion A} :
    Flow.Runs system (expect op e) h () t ↔ op h = some (e,t) := by
  rw [expect,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨x,u,ran,next⟩
    obtain ⟨ok,rfl⟩ := require_iff.mp next
    cases of_decide_eq_true ok
    exact Flow.Runs.action_iff.mp ran
  · intro hit
    exact ⟨_,_,Flow.Runs.action_iff.mpr hit,require_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

theorem put_iff :
    Flow.Runs system (put i k v out) h () t ↔
      Objects.Set invoke h i k v (.object i) h.nodes.length (out,t) :=
  expect_iff.trans Objects.set_iff.symm

theorem denied_iff {key : Restricted} {a : Access} :
    Flow.Runs system (denied key a) h () t ↔ Denied h key a t := by
  cases a with
  | read => exact expect_iff.trans Objects.get_iff.symm
  | write => exact put_iff
  | writeObject => exact Flow.Runs.read_iff.trans (Flow.Runs.write_iff.trans put_iff)

theorem query_iff {k : V → Code A} {answer : A} :
    Flow.Runs system (.request q k) h answer t ↔
      ∃ x, query h q = some x ∧ Flow.Runs system (k x) h answer t := by
  rw [Flow.Runs.request_iff,and_iff_right (show system.permit _ _ from trivial)]
  constructor
  · rintro ⟨a,u,ran,rest⟩
    change Flow.Runs system (expand q) h a u at ran
    rw [expand,Flow.Runs.action_iff] at ran
    obtain ⟨x,hit,eq⟩ := Objects.Assign.map_some ran
    cases eq
    exact ⟨a,hit,rest⟩
  · rintro ⟨x,hit,rest⟩
    exact ⟨x,h,Flow.Runs.action_iff.mpr (by change (query h q).map _ = _; rw [hit]; rfl),rest⟩

theorem event_iff {e : Event} :
    Flow.Runs system (event e) h () t ↔ Acts h e t := by
  cases e with
  | assign => exact put_iff
  | define => exact expect_iff
  | denied => exact denied_iff
  | save x q =>
    rw [event,query_iff,Acts]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff,and_iff_right rfl]
    exact eq_comm
  | compare a b =>
    rw [event,query_iff,Acts]
    constructor
    · rintro ⟨x,one,rest⟩
      obtain ⟨y,two,test⟩ := query_iff.mp rest
      obtain ⟨same,rfl⟩ := require_iff.mp test
      cases (Test262.Properties.same_iff x y).mp same
      exact ⟨rfl,x,one,two⟩
    · rintro ⟨rfl,x,one,two⟩
      exact ⟨x,one,query_iff.mpr ⟨x,two,require_iff.mpr
        ⟨(Test262.Properties.same_iff x x).mpr rfl,rfl⟩⟩⟩

end JsProof.Test262.BoundCommands
