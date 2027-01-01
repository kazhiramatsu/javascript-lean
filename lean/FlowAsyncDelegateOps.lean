import FlowJobQueue
import FlowSeries
import Test262AsyncDelegate

/-! Object effects, the host job and reaction FIFO share a single world.
    Steps describe the expected handlers. They do not supply the queue
    head. Each alloc, subscribe or settle is a separate instruction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

structure World where
  heap : Store
  machine : Machine
  pending : List Step

abbrev Code := Flow.Plan World Unit (List Turn)
abbrev System := Flow.System World Unit (List Turn)
variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

def applyOp (cmd : Command) (state : World) : Option World :=
  (cmd.apply state.machine.tasks).map fun q =>
    {state with machine := {state.machine with tasks := q}}

def command (cmd : Command) : Code Unit :=
  .action (fun state => (applyOp cmd state).map (fun next => ((),next))) "invalid promise command"

def issue := Flow.Series.compile command

theorem command_iff {cmd : Command} {v : World} :
    Flow.Runs sys (command cmd) w () v ↔ applyOp cmd w = some v := by
  rw [command,Flow.Runs.action_iff]
  cases applyOp cmd w with
  | none => exact ⟨fun a => (by cases a),fun a => (by cases a)⟩
  | some =>
    rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq,and_iff_right rfl]

theorem issue_iff {host : Option Nat} {q : Tasks} {cs : List Command} :
    Flow.Runs sys (issue cs) ⟨h,⟨host,q⟩,xs⟩ () w ↔
      ∃ result, AsyncEdge.issue q cs = some result ∧ w = ⟨h,⟨host,result⟩,xs⟩ := by
  induction cs generalizing q with
  | nil =>
    rw [issue,Flow.Series.empty]
    constructor
    · exact fun eq => ⟨q,rfl,eq.symm⟩
    · rintro ⟨_,eq,rfl⟩
      cases eq
      rfl
  | cons cmd more ih =>
    rw [issue,Flow.Series.cons,AsyncEdge.issue]
    cases run : cmd.apply q with
    | none =>
      constructor
      · rintro ⟨_,first,_⟩
        have bad := command_iff.mp first
        rw [applyOp,run] at bad
        cases bad
      · rintro ⟨_,bad,_⟩
        cases bad
    | some r =>
      have ok : applyOp cmd ⟨h,⟨host,q⟩,xs⟩ = some ⟨h,⟨host,r⟩,xs⟩ := by
        rw [applyOp,run]
        rfl
      constructor
      · rintro ⟨_,first,rest⟩
        cases Option.some.inj (ok.symm.trans (command_iff.mp first))
        exact ih.mp rest
      · exact fun rest => ⟨_,command_iff.mpr ok,ih.mpr rest⟩

theorem issue_append {cs ds : List Command} {v : World} :
    Flow.Runs sys (issue (cs ++ ds)) w () v ↔
      ∃ mid, Flow.Runs sys (issue cs) w () mid ∧ Flow.Runs sys (issue ds) mid () v :=
  Flow.Series.append

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.command_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.issue_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.issue_append
