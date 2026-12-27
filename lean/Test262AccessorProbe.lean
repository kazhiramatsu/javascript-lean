import Test262Accessor
import Test262SearchEffectsTrace

/-! Bridge the exact lookup at each array position to OrdinaryGet and
the getter's ordered effects. The observed descriptor may belong to an
ancestor. A missing getter on a present descriptor differs from a hole. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.AccessorScripts
open Objects ArrayCallback CallbackScripts

variable {functions : Table} {q : Loop State} {h t : Realm} {k : Nat}
  {owner getter : ObjectId} {setter : Option ObjectId} {en conf : Bool}
  {e : V} {s : Progress}

theorem present {d : Descriptor} (installed : q.ops = ops functions)
    (found : search h q.receiver (Assign.indexKey k) h.nodes.length = some (some ⟨owner,d⟩)) :
    q.probe h k = (SearchEffects.read h (.object q.receiver) (some d)).map (Outcome.map some) := by
  have seen : q.ops.base.has h q.receiver (Assign.indexKey k) = some (.normal true,h) := by
    rw [installed]
    change (search h q.receiver (Assign.indexKey k) h.nodes.length).map (fun hit => (Completion.normal hit.isSome,h)) = _
    rw [found]
    rfl
  have read : q.ops.base.get h q.receiver (Assign.indexKey k) =
      SearchEffects.read h (.object q.receiver) (some d) := by
    rw [installed]
    change SearchEffects.getProperty h q.receiver _ = _
    rw [SearchEffects.getProperty,found]
    rfl
  rw [Loop.probe]
  cases q.method.probe <;> simp only [ArraySearch.probe,seen,Option.bind,Outcome.bind,ite_true,ArraySearch.read,read]

theorem setter_only (installed : q.ops = ops functions)
    (found : search h q.receiver (Assign.indexKey k) h.nodes.length =
      some (some ⟨owner,.accessor none setter en conf⟩)) :
    q.probe h k = some (.normal (some .undef),h) := by
  rw [present installed found]
  rfl

theorem missing (installed : q.ops = ops functions)
    (absent : search h q.receiver (Assign.indexKey k) h.nodes.length = some none) :
    q.probe h k =
      some (.normal (if q.method.probe = .includes then some .undef else none),h) := by
  have seen : q.ops.base.has h q.receiver (Assign.indexKey k) = some (.normal false,h) := by
    rw [installed]
    change (search h q.receiver (Assign.indexKey k) h.nodes.length).map (fun hit => (Completion.normal hit.isSome,h)) = _
    rw [absent]
    rfl
  have read : q.ops.base.get h q.receiver (Assign.indexKey k) = some (.normal .undef,h) := by
    rw [installed]
    change SearchEffects.getProperty h q.receiver _ = _
    rw [SearchEffects.getProperty,absent]
    rfl
  rw [Loop.probe]
  cases q.method.probe <;> simp only [ArraySearch.probe,seen,Option.bind,Outcome.bind,ArraySearch.read,read] <;> rfl

theorem getter_read {out : Outcome State V} (installed : q.ops = ops functions)
    (found : search h q.receiver (Assign.indexKey k) h.nodes.length =
      some (some ⟨owner,.accessor (some getter) setter en conf⟩))
    (invoked : SearchEffects.user h getter (.object q.receiver) = some out) :
    Get SearchEffects.total h q.receiver (Assign.indexKey k) (.object q.receiver)
       h.nodes.length out ∧ q.probe h k = some (Outcome.map some out) ∧
    ∃ body, SearchEffects.findBody h getter = some body ∧
      body.run (SearchEffects.note h getter (.object q.receiver)) (.object q.receiver) = some out ∧
      (SearchEffects.note h getter (.object q.receiver)).extra.calls =
        (getter,.object q.receiver) :: h.extra.calls := by
  refine ⟨SearchEffects.get_sound ((SearchEffects.original_receiver found).trans invoked),?_,
    SearchEffects.recorded invoked⟩
  rw [present installed found,SearchEffects.read,invoked]
  rfl

theorem getter_abrupt {p : Nat} (installed : q.ops = ops functions)
    (active : p < q.length)
    (found : search h q.receiver (Assign.indexKey (q.window.index p)) h.nodes.length =
      some (some ⟨owner,.accessor (some getter) setter en conf⟩))
    (failed : SearchEffects.user h getter (.object q.receiver) = some (.throwValue e,t))
    (s : Progress) :
    Visits q h s p ⟨.throwValue e,t,[⟨q.window.index p,.throwValue e,none⟩]⟩ := by
  let next : Tick State := ⟨⟨q.window.index p,.throwValue e,none⟩,.throwValue e,t⟩
  have tick : q.tick h s p = some next :=
    tick_iff.mpr ⟨(.throwValue e,t),(getter_read installed found failed).2.1,rfl,rfl⟩
  exact .stop active tick rfl

theorem getter_normal {x : V} (installed : q.ops = ops functions)
    (found : search h q.receiver (Assign.indexKey k) h.nodes.length =
      some (some ⟨owner,.accessor (some getter) setter en conf⟩))
    (invoked : SearchEffects.user h getter (.object q.receiver) = some (.normal x,t))
    (s : Progress) :
    (q.probe h k).bind (q.applySlot s k) = q.present t s k x := by
  rw [(getter_read installed found invoked).2.1]
  rfl

end JsProof.Test262.AccessorScripts
