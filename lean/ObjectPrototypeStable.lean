import ObjectPrototypeChangeRules

/-! Immutable prototype links compare the current and proposed
identities directly. In particular, an object whose immutable link is
null rejects every object, including objects that cannot form cycles. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Prototypes.Change
variable {S : Type}

theorem immutable_result {h : Heap S} {root : ObjectId} {o : Object}
    (found : h.node root = some o) (p : Option ObjectId) (api : API) :
    run root api h (.object root) (encode p) =
      some (finish api root (.normal (decide (p = o.prototype)),h)) := by
  unfold run runWith
  rw [decode_encode]
  change (update root h root p).map (finish api root) = _
  unfold update
  rw [ite_eq_left rfl,found]
  rfl

theorem immutable_null {h : Heap S} {root : ObjectId} {o : Object}
    (found : h.node root = some o) (proto : o.prototype = none) (i : ObjectId) :
    run root .object h (.object root) (.object i) = some (.typeError,h) ∧
    run root .reflect h (.object root) (.object i) =
      some (.normal (.primitive (.flag false)),h) ∧
    run root .object h (.object root) (.primitive .null) = some (.normal (.object root),h) ∧
    run root .reflect h (.object root) (.primitive .null) =
      some (.normal (.primitive (.flag true)),h) := by
  have first := immutable_result found (some i) .object
  have second := immutable_result found (some i) .reflect
  have third := immutable_result found none .object
  have fourth := immutable_result found none .reflect
  rw [proto] at first second third fourth
  exact ⟨first,second,third,fourth⟩

end JsProof.Objects.Prototypes.Change
