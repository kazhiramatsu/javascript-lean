import Test262CallArgumentsCell

/-!
Deletion and creation use the ordinary heap algorithms before synchronizing the exotic parameter map. A successful deletion detaches even if the slot is restored in the next instruction. A denied deletion leaves both the heap and map intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallArguments
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open Objects.Assign (indexKey lengthKey)
open Objects.Arguments (Binding visible size)
open ArgumentScripts (withMethods calleeDescriptor calleeKey)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter)

theorem count_actual (strict : Bool) (xs : List V) :
    count (make strict xs) = some (num xs.length) := by
  have node : (make strict xs).node 1 = some (bag strict xs) := rfl
  unfold count readKey Objects.get
  rw [Objects.search,node]
  change (do
    let (.normal v,_) ← (match (bag strict xs).own lengthKey with
      | some d => some (some (Objects.Found.mk 1 d))
      | none => match (bag strict xs).prototype with
        | none => some none
        | some p => Objects.search (make strict xs) p lengthKey 1).map (fun (hit : Option Objects.Found) =>
      Objects.readDescriptor inaccessible (make strict xs) (.object 1) (hit.map Objects.Found.descriptor)) | none
    pure v) = _
  rw [count_own]
  rfl

theorem locked {s : State} {o d}
    (node : s.heap.node 1 = some o) (entry : o.own (indexKey 0) = some d)
    (fixed : d.configurable = false) : erase s = some (false,s) := by
  unfold erase
  rw [Objects.Deletion.remove_iff.mpr (.locked node entry fixed)]
  rfl

theorem gone {s : State} {h : Store}
    (ok : Objects.Deletion.Removed s.heap 1 (indexKey 0) (.normal true,h)) :
    erase s = some (true,⟨h,⟨s.param.value,false⟩⟩) := by
  obtain ⟨_,o,_,now,gone,_⟩ := ok.gone
  have syncNone : sync s.param h = some ⟨s.param.value,false⟩ := by
    unfold sync
    refine repack now ?_
    change some (s.param.sync (o.own (indexKey 0))) = _
    rw [gone]
    cases s.param with | mk v l => cases l <;> rfl
  unfold erase
  rw [Objects.Deletion.remove_iff.mpr ok]
  exact repack rfl (repack syncNone rfl)

theorem unlink (v : V) (updates : List Store) :
    updates.foldl (fun b h => ((sync b h).getD b)) (Binding.mk v false) = ⟨v,false⟩ := by
  induction updates with
  | nil => rfl
  | cons t ts ih =>
    have off : (sync ⟨v,false⟩ t).getD ⟨v,false⟩ = ⟨v,false⟩ := by
      unfold sync
      cases t.node 1 <;> rfl
    rw [List.foldl_cons,off]
    exact ih

theorem independent {s t : State} {v : V} (off : s.param.linked = false)
    (write : recreate s v = some t) : t.param = s.param := by
  obtain ⟨⟨c,h⟩,_,rest⟩ := unpack write
  cases c with
  | normal ok =>
    cases ok with
    | false => cases rest
    | true =>
      obtain ⟨b,after,e⟩ := unpack rest
      cases e
      obtain ⟨o,_,e⟩ := unpack after
      cases e
      change s.param.sync (o.own (indexKey 0)) = s.param
      unfold Binding.sync
      rw [off]
      rfl
  | _ => cases rest

theorem restored (strict : Bool) (v w x : V) :
    ∃ s t u, assign (start strict v) w = some s ∧ erase s = some (true,t) ∧
      readAt t.heap 0 = some .undef ∧ recreate t x = some u ∧ readAt u.heap 0 = some x ∧
      t.param = ⟨w,false⟩ ∧ u.param = ⟨w,false⟩ ∧ count u.heap = some (num 1) := by
  cases strict <;> exact ⟨_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.CallArguments
