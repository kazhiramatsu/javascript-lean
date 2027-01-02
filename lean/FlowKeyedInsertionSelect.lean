import FlowKeyedTableInput
import Test262KeyedInsertRealm

/-!
Look up Map and WeakMap methods by their actual holder and operation,
before argument evaluation. Both successful and rejected calls use this
same selection plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.KeyedRequestComposition
open Objects Flow.Linear

def site (s : KeyedTable.State) (i : ObjectId) (op : Keyed.Insert.Op) : Query.Op KeyedInsert.Site :=
  fetch (KeyedTable.owner s i) fun b =>
  fetch (KeyedInsert.asOwner b) fun o =>
    let a := KeyedInsert.Site.mk o op
    (KeyedTableComposition.expect s.heap i a.property (.object a.id)).bind fun _ => .done a

theorem site_eq (s : KeyedTable.State) (i : ObjectId) (op : Keyed.Insert.Op) :
    Query.eval (site s i op) = KeyedInsert.select s i op := by
  rw [site,Query.lookup,KeyedInsert.select]
  apply continue_eq; intro _
  rw [Query.lookup];apply continue_eq;intro _
  dsimp only
  rw [Query.bind,KeyedTableComposition.expect_eq]
  rfl

end JsProof.Test262.KeyedRequestComposition
