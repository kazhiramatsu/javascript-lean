import Test262ErrorPrototypeDescriptor

/-!
The prototype has no [[ErrorData]]. A fresh construction through its constructor property does. Replacing toString changes method resolution without changing this distinction. Object.prototype.valueOf preserves the exact receiver identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorPrototype
open JsProof.Values JsProof.Objects
open Objects.Conversion (toStringKey valueOfKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData create)
open ErrorFamily (Family)

abbrev Store := ErrorRender.Store
abbrev Roles := ErrorFamily.Role
def key := varKey "constructor"
def root := ErrorRender.objectPrototype.put valueOfKey (.data (.object 5) true false true)
def proto := ErrorRender.errorPrototype.put key (.data (.object 4) true false true)
def base : Store := ⟨[root,proto,{},{},ErrorRender.errorConstructor,{}],[]⟩

def replaced := proto.put toStringKey (.data (.object 3) true false true)
def instanceHeap := (ErrorRender.allocate base none).2
def update (h : Store) := h.setNode 1 replaced
def modified := update instanceHeap

def dispatch (role : Roles) (h : Heap S) : Option (Outcome S V) :=
  if role.callable then none else some (.typeError,h)

theorem no_call (f : Family) :
    Get ErrorRender.noGetters base 4 prototype (.object 4) 1 (.normal (.object 1),base) ∧
    ErrorFamily.initialRole f.proto = .prototype ∧
    dispatch (ErrorFamily.initialRole f.proto) ErrorFamily.initial =
      some (.typeError,ErrorFamily.initial) := by
  cases f <;> exact ⟨get_iff.mpr rfl,rfl,rfl⟩

def ObjectTag (value : Text) := ∀ call,
  Get call base 0 toStringKey (.object 0) 1 (.normal (.object 3),base) ∧
  Set call base 1 toStringKey (.object 3) (.object 1) 1 (.normal true,update base) ∧
  Get call (update base) 1 toStringKey (.object 1) 1 (.normal (.object 3),update base) ∧
  ownsData (update base) 1 = false ∧
  Tagging.run (tags call) (update base) (.object 1) = some (.normal (text value),update base)

theorem tag_object : ObjectTag (ascii "[object Object]") :=
  fun _ => ⟨get_iff.mpr rfl,set_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩

theorem tag_object_iff : ObjectTag s ↔ s = ascii "[object Object]" := by
  constructor
  · intro a
    have same := (a ErrorRender.noGetters).2.2.2.2.symm.trans
      (tag_object ErrorRender.noGetters).2.2.2.2
    cases same
    rfl
  · rintro rfl
    exact tag_object

def Constructor (direct viaValueOf : Text) := ∀ call,
  Get call base 1 key (.object 1) 1 (.normal (.object 4),base) ∧
  create call base true none = some (6,instanceHeap) ∧
  (Objects.Value.object 6 ≠ .undef) ∧ ownsData instanceHeap 6 = true ∧
  Get call instanceHeap 6 key (.object 6) 2 (.normal (.object 4),instanceHeap) ∧
  Lineage.isPrototypeOf (tags call).realm instanceHeap (.object 1) (.object 6) =
    some (.normal true,instanceHeap) ∧
  Get call instanceHeap 0 toStringKey (.object 0) 1 (.normal (.object 3),instanceHeap) ∧
  Set call instanceHeap 1 toStringKey (.object 3) (.object 1) 1 (.normal true,modified) ∧
  Get call modified 6 toStringKey (.object 6) 2 (.normal (.object 3),modified) ∧
  Tagging.run (tags call) modified (.object 6) = some (.normal (text direct),modified) ∧
  Get call modified 6 valueOfKey (.object 6) 3 (.normal (.object 5),modified) ∧
  Lineage.coerce (tags call).realm modified (.object 6) = some (.normal 6,modified) ∧
  Get call modified 6 toStringKey (.object 6) 2 (.normal (.object 3),modified) ∧
  Tagging.run (tags call) modified (.object 6) = some (.normal (text viaValueOf),modified)

theorem instance_tag : Constructor (ascii "[object Error]") (ascii "[object Error]") :=
  fun call => ⟨get_iff.mpr rfl,ErrorRender.same_allocation rfl call _ _,
    (by intro e;cases e),rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl,set_iff.mpr rfl,get_iff.mpr rfl,
    rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl,rfl⟩

theorem constructor_iff : Constructor s t ↔ s = ascii "[object Error]" ∧ t = ascii "[object Error]" := by
  constructor
  · intro a
    obtain ⟨_,_,_,_,_,_,_,_,_,x,_,_,_,y⟩ := a ErrorRender.noGetters
    obtain ⟨_,_,_,_,_,_,_,_,_,z,_,_,_,_⟩ := instance_tag ErrorRender.noGetters
    have p := x.symm.trans z
    have q := y.symm.trans z
    cases p
    cases q
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact instance_tag

end JsProof.Test262.ErrorPrototype
