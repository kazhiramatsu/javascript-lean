import Test262Arguments

/-!
Every surviving link is backed by a writable data property in the
updated heap. An absent, accessor or non-writable entry severs the
link permanently, even when a later descriptor recreates it.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ArgumentScripts
open Objects DescriptorScripts

variable {o : Object} {h t : Store} {ls rest : List Link} {l : Link}
  {strict helper : Bool} {m n final : Frame} {s : Statement} {ss : List Statement}

def WritableAt (o : Object) (key : Key) : Prop :=
  ∃ v e c, o.own key = some (.data v true e c)

theorem Refreshed.writable_at (steps : Refreshed o h ls t rest) (mem : l ∈ rest) :
    WritableAt o l.key := by
  induction steps with
  | done => cases mem
  | @next h t a ls rest v _ _ ih =>
    unfold retain at mem
    cases kept : (updatedBinding o a v).linked with
    | false =>
      rw [kept] at mem
      exact ih mem
    | true =>
      rw [kept] at mem
      cases mem with
      | tail _ old => exact ih old
      | head =>
        have live := Arguments.sync_coherent ⟨v,true⟩ (o.own l.key)
        obtain ⟨e,c,own⟩ := live kept
        exact ⟨_,e,c,own⟩

theorem Transition.writable_at (step : Transition strict helper m s n) (mem : l ∈ n.links) :
    ∃ o, n.heap.node n.id = some o ∧ WritableAt o l.key := by
  obtain ⟨_,_,obj,_,_,node,sync,identity⟩ := step
  refine ⟨obj,?_,sync.writable_at mem⟩
  unfold Heap.node
  rw [sync.nodes,identity]
  exact node

theorem Transition.permanent (step : Transition strict helper m s n)
    (node : n.heap.node n.id = some o) (gone : ¬ WritableAt o l.key)
    (later : Steps strict helper n ss final) : l ∉ final.links := by
  apply later.no_relink
  intro mem
  obtain ⟨a,hit,live⟩ := step.writable_at mem
  rw [node] at hit
  cases hit
  exact gone live

theorem Transition.after_delete (step : Transition strict helper m s n)
    (node : n.heap.node n.id = some o) (gone : o.own l.key = none)
    (later : Steps strict helper n ss final) : l ∉ final.links := by
  apply step.permanent node _ later
  rintro ⟨_,_,_,present⟩
  rw [gone] at present
  cases present

end JsProof.Test262.ArgumentScripts
