import FlowDeleteOperator
import FlowObjectAccept
import FlowComponent
import Test262DeleteArgs

/-!
A successful ordinary removal updates the mapped arguments object before
refreshing its links. Process the links in order, carrying each changed
binding to the next lookup. A denied sloppy deletion skips this pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.DeleteComposition.Arguments
open Objects DeleteArgs
open ArgumentScripts (Frame Link Refreshed updatedBinding retain)
open DescriptorScripts (bindName)
open Flow.ObjectEffect (normal normal_iff)

abbrev Store := DescriptorScripts.Store
abbrev Kernel := Flow.Plan Store Empty Unit
abbrev isolated : Flow.System Store Empty Unit := Flow.plain Empty.elim

def refresh (o : Object) : List Link → Kernel (List Link)
  | [] => .done []
  | l::ls => .read fun h =>
    match DescriptorScripts.lookup h l.name with
    | none => .blocked "missing linked binding"
    | some v =>
      .write (bindName h l.name (updatedBinding o l v).value)
        ((refresh o ls).bind fun rest => .done (retain o l v rest))

variable {o : Object} {h t : Store} {ls rest : List Link}
  {i : ObjectId} {k : Key} {strict b : Bool} {f g : Frame}

theorem refresh_iff :
    Flow.Runs isolated (refresh o ls) h rest t ↔ Refreshed o h ls t rest := by
  induction ls generalizing h rest with
  | nil =>
    rw [refresh]
    exact ⟨fun ran => (by cases ran; exact .done _),fun ran => by cases ran; exact .done⟩
  | cons l ls ih =>
    rw [refresh,Flow.Runs.read_iff]
    constructor
    · intro ran
      split at ran
      · cases ran
      · rename_i v found
        obtain ⟨_,_,tail,done⟩ := Flow.Runs.bind_iff.mp (Flow.Runs.write_iff.mp ran)
        cases done
        exact .next found (ih.mp tail)
    · intro ok
      cases ok with
      | next found tail =>
        rw [found]
        exact .write (Flow.Runs.bind (ih.mpr tail) .done)

def change (strict : Bool) (i : ObjectId) (k : Key) (ls : List Link) :
    Kernel (Bool × List Link) :=
  normal (DeleteComposition.remove strict i k) fun
    | false => .done (false,ls)
    | true => .read fun h => match h.node i with
      | none => .blocked "missing arguments object"
      | some o => (refresh o ls).bind fun rest => .done (true,rest)

theorem normal_remove_iff :
    Flow.Runs isolated (DeleteComposition.remove strict i k) h (.normal b) t ↔
      Deletion.Removed h i k (.normal b,t) ∧ (b = false → strict = false) := by
  rw [remove_exact]
  constructor
  · intro ok
    obtain ⟨_,step,done⟩ := Assign.map_some ok
    have removed := Deletion.remove_iff.mp step
    cases removed with
    | missing node absent =>
      cases done; exact ⟨.missing node absent,fun bad => by cases bad⟩
    | erase node has cfg =>
      cases done; exact ⟨.erase node has cfg,fun bad => by cases bad⟩
    | locked node has cfg =>
      cases strict <;> cases done
      exact ⟨.locked node has cfg,fun _ => rfl⟩
  · rintro ⟨removed,sloppy⟩
    dsimp only
    rw [Deletion.remove_iff.mpr removed]
    cases b with
    | false => rw [sloppy rfl]; rfl
    | true => rfl

theorem change_iff :
    Flow.Runs isolated (change strict i k ls) h (b,rest) t ↔
      (b = false ∧ strict = false ∧ Deletion.Removed h i k (.normal false,h) ∧
        t = h ∧ rest = ls) ∨
      (b = true ∧ ∃ u o, Deletion.Removed h i k (.normal true,u) ∧ u.node i = some o ∧
        Refreshed o u ls t rest) := by
  rw [change,normal_iff]
  constructor
  · rintro ⟨status,u,step,tail⟩
    obtain ⟨removed,allowed⟩ := normal_remove_iff.mp step
    cases status with
    | false =>
      obtain ⟨same,rfl⟩ := Flow.Runs.done_iff.mp tail
      cases same
      cases removed.denied.1
      exact .inl ⟨rfl,allowed rfl,removed,rfl,rfl⟩
    | true =>
      rw [Flow.Runs.read_iff] at tail
      split at tail
      · cases tail
      · rename_i o found
        obtain ⟨_,_,linked,done⟩ := Flow.Runs.bind_iff.mp tail
        obtain ⟨same,rfl⟩ := Flow.Runs.done_iff.mp done
        cases same
        exact .inr ⟨rfl,u,o,removed,found,refresh_iff.mp linked⟩
  · rintro (⟨rfl,rfl,denied,rfl,rfl⟩ | ⟨rfl,u,o,deleted,found,linked⟩)
    · exact ⟨false,_,normal_remove_iff.mpr ⟨denied,fun _ => rfl⟩,.done⟩
    · refine ⟨true,u,normal_remove_iff.mpr ⟨deleted,fun bad => by cases bad⟩,.read ?_⟩
      rw [found]
      exact Flow.Runs.bind (refresh_iff.mpr linked) .done

theorem member_iff :
    Member strict f k b g ↔
      DescriptorScripts.lookup f.heap "arguments" = some (.object f.id) ∧ g.id = f.id ∧
      Flow.Runs isolated (change strict f.id k f.links) f.heap (b,g.links) g.heap := by
  constructor
  · intro ok
    cases ok with
    | denied seen denied sloppy =>
      exact ⟨seen,rfl,change_iff.mpr (.inl ⟨rfl,sloppy,denied,rfl,rfl⟩)⟩
    | success seen removed node synced =>
      exact ⟨seen,rfl,change_iff.mpr (.inr ⟨rfl,_,_,removed,node,synced⟩)⟩
  · rintro ⟨seen,same,run⟩
    cases g with
    | mk t id links =>
      cases same
      rcases change_iff.mp run with ⟨rfl,sloppy,denied,rfl,rfl⟩ | ⟨rfl,u,o,del,node,synced⟩
      · exact .denied seen denied sloppy
      · exact .success seen del node synced

end JsProof.Test262.DeleteComposition.Arguments
