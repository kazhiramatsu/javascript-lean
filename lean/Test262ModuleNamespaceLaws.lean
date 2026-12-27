import Test262ModuleNamespaceInternal

/-!
Binding discovery, value observation, definition and mutation have distinct rules.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open ModuleLive

theorem live {db owner x address s writable old}
    (target : ModuleLive.lookup db owner x = some (.found address))
    (stored : slot address s = some (.direct writable (some old))) :
    has db owner (.name x) = some true ∧
    own db s owner (.name x) = yes (some (exported old)) ∧
    read db s owner (.name x) = yes old := by
  simp only [has,hasExport,own,read,readExport,target,Option.bind_eq_bind,Option.bind,localRead,stored]
  exact ⟨rfl,rfl,rfl⟩

theorem updated {db owner x address s v}
    (target : ModuleLive.lookup db owner x = some (.found address)) :
    own db (put s address (.direct true (some v))) owner (.name x) =
      yes (some (exported v)) :=
  (live target (here _ _ _)).2.1

theorem uninitialized {db owner x address s writable}
    (target : ModuleLive.lookup db owner x = some (.found address))
    (stored : slot address s = some (.direct writable none)) :
    has db owner (.name x) = some true ∧
    own db s owner (.name x) = abrupt .reference ∧
    read db s owner (.name x) = abrupt .reference := by
  simp only [has,hasExport,own,read,readExport,target,Option.bind_eq_bind,Option.bind,localRead,stored]
  exact ⟨rfl,rfl,rfl⟩

theorem delete_present {db owner key} (h : has db owner key = some true) :
    remove db owner key true = abrupt .typeError ∧
    remove db owner key false = yes (.scalar (.flag false)) := by
  unfold remove
  rw [h]
  exact ⟨rfl,rfl⟩

theorem delete_absent {db owner key} (h : has db owner key = some false) (strict : Bool) :
    remove db owner key strict = yes (.scalar (.flag true)) := by
  unfold remove
  rw [h]
  cases strict <;> rfl

theorem set_rejected (owner key v) :
    set owner key v true = abrupt .typeError ∧
    set owner key v false = yes (.scalar (.flag false)) := ⟨rfl,rfl⟩

theorem descriptor_and_assignment {db s owner x v}
    (h : own db s owner (.name x) = yes (some (exported v))) (rhs : V) :
    (exported v).writable = true ∧
    defineProperty db s owner (.name x) {} = yes true ∧
    defineProperty db s owner (.name x) { writable := some false } = yes false ∧
    set owner (.name x) rhs true = abrupt .typeError := by
  unfold defineProperty
  rw [h]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem define_uninitialized {db s owner key}
    (h : own db s owner key = abrupt .reference) (change : Change) :
    defineProperty db s owner key change = abrupt .reference := by
  unfold defineProperty
  rw [h]
  rfl

theorem tag_fixed (db s owner) :
    own db s owner .tag = yes (some tag) ∧
    defineProperty db s owner .tag {writable := some true} = yes false ∧
    remove db owner .tag true = abrupt .typeError := ⟨rfl,rfl,rfl⟩

theorem no_prototype (owner : String) :
    prototype owner = .scalar .null ∧ extensible owner = false ∧
    preventExtensions owner = true ∧
    setPrototype owner true true = yes (.space owner) ∧
    setPrototype owner true false = abrupt .typeError := ⟨rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ModuleNamespace
