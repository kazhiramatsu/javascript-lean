import Test262WithEvalHeap

/-!
Generic heap postconditions for deletion and replacement, with a fresh ID for any allocated RHS. The outer p1 survives. Fetching p1 after leaving the with record reads the global value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithEval
open Objects
open GeneratorMeta (key flag unpack repack)

def Item.nodes : Item → List Object
  | .atom _ => []
  | i => [i.node]

def packed (g : Object) (o : Object) (rest : List Object) (code : Code) : Store :=
  ⟨g::o::rest,code⟩

theorem initial_shape (outside old removing caught) :
    initial outside old removing caught =
      packed (global outside caught) (holder (old.value 2) removing) old.nodes (old.code 2) := by
  cases old <;> rfl

theorem entered (outside caught o rest code) :
    enter (packed (global outside caught) o rest code) =
      some (packed (global outside caught) o rest code) := rfl

theorem removed (g old rest code) :
    removeProperty (packed g (holder old true) rest code) =
      some (flag true,packed g { properties := [(key "del",.fresh (flag false))] } rest code) :=
  rfl

def deleted : Object := { properties := [(key "del",.fresh (flag true))] }

theorem remove_effects (outside old caught) :
    execute .remove (initial outside old true caught) =
      some (flag true,packed (global outside caught) deleted old.nodes (old.code 2)) := by
  rw [initial_shape]
  rfl

def after (g : Object) (rest : List Object) (code : Code) (i : Item) :=
  let id := rest.length + 2
  packed g (holder (i.value id) false) (rest ++ i.nodes) (i.code id ++ code)

theorem replacement (outside caught old rest code i) :
    execute (.set i) (packed (global outside caught) (holder old false) rest code) =
      some (i.value (rest.length + 2),after (global outside caught) rest code i) := by
  cases i with
  | atom =>
    simp only [after,Item.nodes,List.append_nil]
    rfl
  | record | triple | constant => rfl

theorem replace_effects (outside old caught i) :
    execute (.set i) (initial outside old false caught) =
      some (i.value (old.nodes.length + 2),after (global outside caught) old.nodes (old.code 2) i) := by
  rw [initial_shape]
  exact replacement ..

theorem outside_preserved {outside old caught op v h}
    (ok : execute op (initial outside old op.deleting caught) = some (v,h)) :
    h.node 0 = some (global outside caught) ∧
    fetch (scope "p1") [globalScope] globalScope h = some (outside.value,h) := by
  cases op with
  | remove =>
    rw [Update.deleting,remove_effects] at ok
    cases ok
    cases caught <;> exact ⟨rfl,rfl⟩
  | set i =>
    rw [Update.deleting,replace_effects] at ok
    cases ok
    cases caught <;> exact ⟨rfl,rfl⟩

theorem deleted_absent (outside old caught) :
    ∃ t, execute .remove (initial outside old true caught) = some (flag true,t) ∧
      t.node 1 = some deleted ∧ deleted.own (key "p1") = none ∧
      deleted.own (key "del") = some (.fresh (flag true)) :=
  ⟨_,remove_effects ..,rfl,rfl,rfl⟩

end JsProof.Test262.WithEval
