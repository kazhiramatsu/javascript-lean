import FlowClassComputedInstall

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ComputedFlow
open Values Objects WithComputed
open Flow (Plan Runs)
open ClassFlow (Dispatch Reply ProgramStep)

def members (q : Queue) : List Item → ScriptStep Queue
  | [] => .done q
  | first::rest => (element q first).bind (fun y => members y rest)

variable {s t : State} {q y : Queue} {xs ys : List Item}

theorem members_iff :
    Runs machine (members q xs) s y t ↔ collect (q.stage s) xs = some (y.stage t) := by
  induction xs generalizing q s with
  | nil => rw [members,Runs.done_iff,collect,Option.some.injEq,stage_eq]
  | cons x xs ih =>
    rw [members,Runs.bind_iff,collect]
    constructor
    · rintro ⟨a,u,first,tail⟩
      rw [element_iff.mp first]
      exact ih.mp tail
    · cases first : (q.stage s).step x with
      | none => intro bad; cases bad
      | some stage =>
        intro ok
        exact ⟨Queue.ofStage stage,world stage,element_iff.mpr first,ih.mpr ok⟩

def Collected (q : Queue) (s : State) (xs : List Item) (y : Queue) (t : State) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (members q xs) s) (Flow.VM.start (.done y) t)

theorem collected_iff :
    Collected q s xs y t ↔ collect (q.stage s) xs = some (y.stage t) :=
  Flow.VM.execution_iff.trans members_iff

theorem names_in_order (exec : Collected q s xs y t) :
    ∃ keys, NameTrace s.global xs keys t.global ∧ keys.length = xs.length := by
  obtain ⟨keys,trace⟩ := source_order (collected_iff.mp exec)
  exact ⟨keys,trace,trace.length.symm⟩

theorem members_append :
    Collected q s (xs ++ ys) y t ↔
      ∃ a u, Collected q s xs a u ∧ Collected a u ys y t := by
  induction xs generalizing q s with
  | nil =>
    constructor
    · intro done
      exact ⟨q,s,collected_iff.mpr rfl,done⟩
    · rintro ⟨a,u,first,second⟩
      have read := collected_iff.mp first
      rw [collect,Option.some.injEq,stage_eq] at read
      obtain ⟨rfl,rfl⟩ := read
      exact second
  | cons x xs ih =>
    rw [List.cons_append,Collected,Flow.VM.execution_iff,members,Runs.bind_iff]
    constructor
    · rintro ⟨next,v,head,tail⟩
      obtain ⟨a,u,front,back⟩ := ih.mp (Flow.VM.execution_iff.mpr tail)
      exact ⟨a,u,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
        ⟨next,v,head,Flow.VM.execution_iff.mp front⟩),back⟩
    · rintro ⟨a,u,first,last⟩
      have run := Flow.VM.execution_iff.mp first
      rw [members,Runs.bind_iff] at run
      obtain ⟨next,v,head,tail⟩ := run
      exact ⟨next,v,head,Flow.VM.execution_iff.mp
        (ih.mpr ⟨a,u,Flow.VM.execution_iff.mpr tail,last⟩)⟩

end JsProof.Test262.Classes.ComputedFlow
