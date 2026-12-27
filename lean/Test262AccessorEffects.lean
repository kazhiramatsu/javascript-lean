import Test262AccessorProbe

/-! Length lookup precedes callback validation. A failed element read
ends the traversal at that exact position. All completed getter effects
survive until the throw, including earlier writes and deletions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.AccessorScripts
open Objects ArrayCallback CallbackScripts

variable {functions : Table} {q : Loop State} {h start boxed t u : Realm}
  {owner receiver getter : ObjectId} {setter : Option ObjectId} {en conf : Bool}
  {e size : V} {n : ArraySearch.Offset} {r : Request} {c : Call}

theorem length_abrupt
    (request : c.request h = some (r,start))
    (box : ArraySearch.toObject (ops functions).base start r.receiver = some (.normal receiver,boxed))
    (found : search boxed receiver Assign.lengthKey boxed.nodes.length =
      some (some ⟨owner,.accessor (some getter) setter en conf⟩))
    (failed : SearchEffects.user boxed getter (.object receiver) = some (.throwValue e,t)) :
    Invoked functions h c (.throwValue e,t) ∧
    Executes (ops functions) start r ⟨.throwValue e,t,[]⟩ := by
  have get : (ops functions).base.get boxed receiver Assign.lengthKey = some (.throwValue e,t) :=
    (SearchEffects.original_receiver found).trans failed
  have run : Executes (ops functions) start r ⟨.throwValue e,t,[]⟩ :=
    .thrown (length_before_callback box get)
  exact ⟨⟨_,_,_,request,run,Nat.zero_le _,rfl⟩,run⟩

theorem invalid_after_length
    (request : c.request h = some (r,start))
    (box : ArraySearch.toObject (ops functions).base start r.receiver = some (.normal receiver,boxed))
    (found : search boxed receiver Assign.lengthKey boxed.nodes.length =
      some (some ⟨owner,.accessor (some getter) setter en conf⟩))
    (observed : SearchEffects.user boxed getter (.object receiver) = some (.normal size,t))
    (converted : (ops functions).base.convert t size = some (.normal n,u))
    (invalid : (ops functions).callable u r.callback = false) :
    Performs functions h (.throws .typeError c) u ∧
    Executes (ops functions) start r ⟨.typeError,u,[]⟩ := by
  have get : (ops functions).base.get boxed receiver Assign.lengthKey = some (.normal size,t) :=
    (SearchEffects.original_receiver found).trans observed
  have run : Executes (ops functions) start r ⟨.typeError,u,[]⟩ :=
    .typeError ((captured box get converted).trans (invalid_callback invalid))
  exact ⟨⟨_,⟨_,_,_,request,run,Nat.zero_le _,rfl⟩,rfl⟩,run⟩

theorem edits_before_throw {p : Nat} {edits : List SearchEffects.Action} {failure : SearchEffects.Fault}
    (installed : q.ops = ops functions) (active : p < q.length)
    (found : search h q.receiver (Assign.indexKey (q.window.index p)) h.nodes.length =
      some (some ⟨owner,.accessor (some getter) setter en conf⟩))
    (code : SearchEffects.findBody h getter = some (.simple ⟨edits,.fail failure⟩))
    (finished : SearchEffects.Acts (SearchEffects.note h getter (.object q.receiver)) edits
      (.normal (),t)) (s : Progress) :
    ∃ id after, Visits q h s p
      ⟨.throwValue (.object id),after,[⟨q.window.index p,.throwValue (.object id),none⟩]⟩ ∧
      t.node id = none ∧ after.extra.base = t.extra.base ∧ after.extra.calls = t.extra.calls ∧
      ∀ j old, t.node j = some old → after.node j = some old := by
  obtain ⟨id,after,made,fresh,_,same,calls,kept⟩ := SearchEffects.fresh_error t failure
  have failed : SearchEffects.user h getter (.object q.receiver) = some (.throwValue (.object id),after) := by
    rw [SearchEffects.user,code]
    exact (SearchEffects.explicit_throw finished failure (.object q.receiver)).trans (congrArg some made)
  exact ⟨id,after,getter_abrupt installed active found failed s,fresh,same,calls,kept⟩

end JsProof.Test262.AccessorScripts
