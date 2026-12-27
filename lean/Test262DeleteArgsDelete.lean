import Test262DeleteArgsRead

/-!
Successful deletion removes the mapped index after ordinary deletion.
A locked property in strict code cannot complete the assertion normally.
Simple parameter and arguments bindings are non-deletable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteArgs
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArgumentScripts (Frame Link Refreshed)
open DescriptorScripts (bindName)

open Deletion (Removed)
open ArgumentScripts (sync_iff updatedBinding retain)

def member (strict : Bool) (f : Frame) (k : Key) : Option (Bool × Frame) := do
  let .object id ← DescriptorScripts.lookup f.heap "arguments" | none
  guard (decide (id = f.id))
  let (.normal result,h) ← (Deletion.remove f.heap id k).map (Deletion.enforce strict) | none
  if result then
    let o ← h.node id
    let (t,rest) ← ArgumentScripts.sync o h f.links
    return (true,⟨t,id,rest⟩)
  return (false,f)

inductive Member (strict : Bool) (f : Frame) (k : Key) : Bool → Frame → Prop where
  | success {h : DescriptorScripts.Store} {o : Object} {t : DescriptorScripts.Store} {rest : List Link} :
    DescriptorScripts.lookup f.heap "arguments" = some (.object f.id) →
    Removed f.heap f.id k (.normal true,h) → h.node f.id = some o →
    Refreshed o h f.links t rest → Member strict f k true ⟨t,f.id,rest⟩
  | denied : DescriptorScripts.lookup f.heap "arguments" = some (.object f.id) →
    Removed f.heap f.id k (.normal false,f.heap) → strict = false → Member strict f k false f

variable {strict result : Bool} {f g : Frame} {k : Key}

theorem member_iff : member strict f k = some (result,g) ↔ Member strict f k result g := by
  unfold member
  constructor
  · intro ok
    obtain ⟨v,read,ok⟩ := unpack ok
    cases v <;> try cases ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases of_decide_eq_true (guarded eq)
    obtain ⟨⟨status,h⟩,applied,ok⟩ := unpack ok
    obtain ⟨out,ran,eq⟩ := Assign.map_some applied
    have deleted := Deletion.remove_iff.mp ran
    cases deleted with
    | locked node own lock =>
      cases strict <;> cases eq <;> cases ok
      exact .denied read (.locked node own lock) rfl
    | missing node absent =>
      cases eq
      obtain ⟨o,present,ok⟩ := unpack ok
      obtain ⟨⟨t,rest⟩,done,ok⟩ := unpack ok
      cases ok
      exact .success read (.missing node absent) present (sync_iff.mp done)
    | erase node own unlocked =>
      cases eq
      obtain ⟨o,present,ok⟩ := unpack ok
      obtain ⟨⟨t,rest⟩,done,ok⟩ := unpack ok
      cases ok
      exact .success read (.erase node own unlocked) present (sync_iff.mp done)
  · intro ok
    cases ok with
    | denied read deleted sloppy =>
      cases sloppy
      rw [read]
      dsimp only [Option.bind,bind]
      rw [decide_eq_true rfl,Deletion.remove_iff.mpr deleted];rfl
    | success read deleted node synced =>
      rw [read]
      dsimp only [Option.bind,bind]
      rw [decide_eq_true rfl,Deletion.remove_iff.mpr deleted]
      exact repack node (repack (sync_iff.mpr synced) rfl)

theorem link_present {o : Object} {a b : DescriptorScripts.Store}
    {before after : List Link} {l : Link} (steps : Refreshed o a before b after)
    (mem : l ∈ after) : o.own l.key ≠ none := by
  induction steps with
  | done => cases mem
  | @next h t head ls rest v read tail ih =>
    unfold retain at mem
    split at mem
    · rename_i live
      cases mem with
      | tail _ prev => exact ih prev
      | head =>
        intro missing
        unfold updatedBinding at live
        rw [missing] at live
        cases live
    · exact ih mem

theorem Member.severed (ok : Member strict f k true g) :
    g.id = f.id ∧ (∃ o, g.heap.node g.id = some o ∧ o.own k = none) ∧
    ∀ l, l ∈ g.links → l ∈ f.links ∧ l.key ≠ k := by
  cases ok with
  | @success h o t rest _ deleted node refreshed =>
    obtain ⟨_,_,_,present,gone,_⟩ := deleted.gone
    cases Option.some.inj (present.symm.trans node)
    have still : t.node f.id = some o := by rw [Heap.node,refreshed.nodes];exact node
    refine ⟨rfl,⟨o,still,gone⟩,?_⟩
    intro l mem
    exact ⟨refreshed.no_new_links mem,fun eq => link_present refreshed mem (eq.symm ▸ gone)⟩

def remove (strict : Bool) (f : Frame) (target : Target) : Option (Bool × Frame) := do
  if let .binding x := target then
    guard (!strict)
    let _ ← DescriptorScripts.lookup f.heap x
    return (false,f)
  member strict f (← target.property)

def Deleted (strict : Bool) (f : Frame) (target : Target) (result : Bool) (g : Frame) : Prop :=
  match target with
  | .binding x => strict = false ∧ (∃ v, DescriptorScripts.lookup f.heap x = some v) ∧
      result = false ∧ g = f
  | .slot i => Member strict f (Assign.indexKey i) result g
  | .callee => Member strict f ArgumentScripts.calleeKey result g

theorem remove_iff {target : Target} :
    remove strict f target = some (result,g) ↔ Deleted strict f target result g := by
  cases target with
  | slot | callee => exact member_iff
  | binding x =>
    constructor
    · intro ok
      cases strict with
      | true => cases ok
      | false =>
        change (DescriptorScripts.lookup f.heap x).bind (fun _ => some (false,f)) =
          some (result,g) at ok
        obtain ⟨v,read,ok⟩ := unpack ok
        cases ok
        exact ⟨rfl,⟨v,read⟩,rfl,rfl⟩
    · rintro ⟨rfl,⟨v,read⟩,rfl,rfl⟩
      exact repack (x := ()) rfl (repack read rfl)
end JsProof.Test262.DeleteArgs
