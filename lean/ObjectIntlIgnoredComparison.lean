import ObjectIntlIgnoredRealm

/-!
Method calls inspect the target's inherited Function.prototype.call.
For DateTimeFormat and NumberFormat, the receiver must miss the active
constructor's prototype. The excluded same-service cases demonstrate why
the restriction is necessary in a legacy realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Ignored
open Options (field)
open ConstructorRealm (instanceObject)

inductive Target where
  | collator | number | date
  deriving Repr, Lean.ToExpr, DecidableEq

def Target.owner : Target → Owner
  | .collator => .collator
  | .number => .number
  | .date => .date

def includeOwner (t : Target) (s : Owner) : Bool :=
  !(legacy t.owner && Identity.same (exposed s) (exposed t.owner))

def secondAllowed (s : Owner) :=
  Identity.same (exposed s) (exposed .collator) ||
  Identity.same (exposed s) (exposed .number) ||
  Identity.same (exposed s) (exposed .date)

def variants (t : Target) (s : Owner) : List Bool :=
  if includeOwner t s then (if secondAllowed s then [true,false] else [true]) else []

theorem allowed (s : Owner) : secondAllowed s = true ↔ s ∈ both := by cases s <;> decide

theorem reached {t s useNew} (mem : useNew ∈ variants t s) :
    includeOwner t s = true ∧ (useNew = true ∨ s ∈ both) := by
  rw [variants] at mem
  split at mem
  next entered =>
    refine ⟨entered,?_⟩
    split at mem
    next double => exact Or.inr ((allowed _).mp double)
    next => exact Or.inl (List.mem_singleton.mp mem)
  next => cases mem

structure Returned (t : Target) (s : Owner) : Prop where
  call : Get calls (first s) t.owner.ctor (field "call") (exposed t.owner) 2
    (.normal (.object 14),first s)
  created : Created (ops (first s)) (fun _ => t.owner.proto) t.owner.service .omitted t.owner.ctor
    (first s) 17 (second s t.owner)
  absent : legacy t.owner = true →
    HasInstance.ResultOf (membership t.owner) (second s t.owner) (exposed t.owner)
      (.object 16) (.normal false,second s t.owner)
  fresh : ∀ id enabled, invokeAt t.owner enabled id false (.object 16) (first s) =
    some (.normal (.object 17),second s t.owner)
  unchanged : (second s t.owner).node 16 = some (instanceObject s.proto)
  distinct : Identity.same (.object 16) (.object 17) = false

theorem returned {t : Target} {s : Owner} (allowed : includeOwner t s = true) : Returned t s := by
  have made : create t.owner (first s) = some (.normal 17,second s t.owner) := by cases t <;> rfl
  have miss (used : legacy t.owner = true) :
      HasInstance.ResultOf (membership t.owner) (second s t.owner) (exposed t.owner)
        (.object 16) (.normal false,second s t.owner) := by
    apply HasInstance.run_iff.mp
    cases t <;> cases s <;> first | rfl | solve | cases allowed | cases used
  refine ⟨get_iff.mpr (by cases t <;> rfl),Intl.created made,miss,?_,rfl,rfl⟩
  intro id enabled
  have later : returnObject t.owner enabled id none (.object 16) 17 (second s t.owner) =
      some (.normal (.object 17),second s t.owner) := by
    unfold returnObject
    split
    next used => exact Legacy.unlinked (miss used)
    next => rfl
  cases t <;> exact later

theorem legacyReuses {t : Target} (mode : legacy t.owner = true) (id : SymbolId) :
    ∃ h, invokeAt t.owner true id false (.object 16) (first t.owner) = some (.normal (.object 16),h) ∧
      h.node 16 = some ((instanceObject t.owner.proto).put (.symbol id) (Legacy.stored 17)) := by
  let o := (instanceObject t.owner.proto).put (.symbol id) (Legacy.stored 17)
  refine ⟨(second t.owner t.owner).setNode 16 o,?_,rfl⟩
  cases t with
  | collator => cases mode
  | number | date => rfl

theorem legacyDisabled (t : Target) (id : SymbolId) :
    invokeAt t.owner false id false (.object 16) (first t.owner) =
        some (.normal (.object 17),second t.owner t.owner) := by cases t <;> rfl

end JsProof.Objects.Intl.Ignored
