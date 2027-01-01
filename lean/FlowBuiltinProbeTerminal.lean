import FlowBuiltinProbeRun

/-!
The persistent edit is determined by the original descriptor.
The final heap is independent of callback implementations and request
policies. A concrete sample realizes the local precondition for every
holder address, without a supplied post-state witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BuiltinProbeComposition
open Objects BuiltinProbe
open PropertyComposition (Code Invocation seq seq_iff)
open Flow (Runs)
variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit} {call : Calls S}
  {i g : ObjectId} {k : Key} {p : Place} {h t u : Heap S} {o : Object}


def last (p : Place) (h : Heap S) (o : Object) :=
  match p.cell with
  | .fixed _ => h
  | _ => h.setNode p.holder (o.erase p.key)

theorem terminal (ran : Result call p h t) :
    ∃ o, h.node p.holder = some o ∧ o.own p.key = some p.cell.descriptor ∧ t = last p h o := by
  unfold Result at ran
  unfold last
  cases cell : p.cell with
  | data site fn =>
    rw [cell] at ran
    exact PropertyComposition.final_heap ran
  | fixed ref =>
    rw [cell] at ran
    obtain ⟨⟨_,_,_,_,_,o,node,own⟩,rfl⟩ := ran
    exact ⟨o,node,own,rfl⟩
  | accessor getter =>
    rw [cell] at ran
    obtain ⟨o,_,node,own,_,deleted,_⟩ := ran
    have expected := (Properties.delete_present node own rfl).1
    exact ⟨o,node,own,congrArg Prod.snd (Option.some.inj (deleted.symm.trans expected))⟩

theorem unique {other : Calls S} (one : Result call p h t) (two : Result other p h u) : t = u := by
  obtain ⟨obj,node,_,rfl⟩ := terminal one
  obtain ⟨alt,found,_,rfl⟩ := terminal two
  cases Option.some.inj (node.symm.trans found)
  rfl

theorem ready (safe : p.cell.allowed = true) (node : h.node p.holder = some o)
    (own : o.own p.key = some p.cell.descriptor) (call : Calls S) (exp : Expansion S) :
    Trace exp (helper call p) h (last p h o) := by
  obtain ⟨t,ran⟩ := effect_iff.mpr (executes safe S call h o node own)
  obtain ⟨obj,found,_,eq⟩ := terminal ran
  cases Option.some.inj (node.symm.trans found)
  exact trace_iff.mpr (eq ▸ ran)

def specimen (p : Place) := ({} : Object).put p.key p.cell.descriptor

theorem present (p : Place) : p.sample.node p.holder = some (specimen p) := by
  let initial : Heap Unit := ⟨List.replicate p.holder {},()⟩
  have atHolder : (initial.allocate (specimen p)).1 = p.holder := List.length_replicate
  have node := Heap.node_allocate initial (specimen p)
  rw [atHolder] at node
  exact node

theorem sample (safe : p.cell.allowed = true) (call : Calls Unit) (exp : Expansion Unit) :
    Trace exp (helper call p) p.sample (last p p.sample (specimen p)) :=
  ready safe (present p) (Object.own_put _ _ _) call exp

end JsProof.Test262.BuiltinProbeComposition
