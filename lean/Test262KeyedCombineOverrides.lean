import Test262KeyedCombineExecute

/-!
Actually define the derived class methods and species getter and perform
both add assignments. A monitored method invocation is outside this
profile's normal path. Constructors using an overridden adder therefore
cannot pass the built-in identity check.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedCombine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Brand Binding Ctor Initial)

open AssignmentProperty (Layout)

def install (h : World) (target : ObjectId) (k : Key) (getter : Bool) : Option World := do
  let (id,t) := h.allocate (ObjectBox.functionObject 0)
  let d := if getter then Descriptor.accessor (some id) none false true
    else ClassDefinition.method id
  ClassBuild.define t target k d

def monitors (h : World) (cls : Layout) : Override → Option World
  | .plain => some h
  | .species => install h cls.ctor (.symbol Symbols.Constant.species.id) true
  | .methods => do
    let t ← install h cls.prototype Keyed.sizeKey false
    let u ← install t cls.prototype Keyed.hasKey false
    install u cls.prototype Keyed.keysKey false

def derive (s : State) (which : Override) : Option State := do
  guard s.cls.isNone
  let (parent,h) ← ClassBuild.extendsParent s.heap (KeyedTable.ctor .set)
  let (cls,u) ← ClassBuild.build h "MySet" parent
  let t ← monitors u cls which
  return {s with heap := t,cls := some (⟨"MySet",.set⟩,cls)}

def Derived (s : State) (which : Override) (z : State) :=
  s.cls = none ∧ ∃ parent h cls u t,
    ClassDefinition.Selected (ClassBuild.base (KeyedTable.ctor .set)) s.heap
      (.object (KeyedTable.ctor .set)) (.normal parent,h) ∧
    ClassBuild.build h "MySet" parent = some (cls,u) ∧ monitors u cls which = some t ∧
    z = {s with heap := t,cls := some (⟨"MySet",.set⟩,cls)}

def setAdd (s : State) (v : V) : Option State := do
  let p := KeyedTable.proto .set
  let (.normal true,t) ← Objects.set plain.calls s.heap p (key "add") v (.object p) s.heap.nodes.length
    | none
  return {s with heap := t}

def patched (s : State) : Option State :=
  let (fn,h) := s.heap.allocate (ObjectBox.functionObject 0)
  setAdd {s with heap := h} (.object fn)

def original : V := .object (KeyedTable.fn .set .add)

def restore (s : State) : Option State := do
  let v ← ObjectBox.lookup s.heap "originalAdd"
  guard (decide (v = original))
  setAdd s v

def Changed (s : State) (v : V) (t : State) :=
  ∃ h, Objects.Set plain.calls s.heap (KeyedTable.proto .set) (key "add") v
    (.object (KeyedTable.proto .set)) s.heap.nodes.length (.normal true,h) ∧ t = {s with heap := h}

def Patched (s t : State) :=
  ∃ i h, s.heap.allocate (ObjectBox.functionObject 0) = (i,h) ∧ Changed {s with heap := h} (.object i) t

variable {s z : State} {h t : World} {i : ObjectId} {k : Key} {b : Bool} {which : Override} {v : V}

theorem installed (ok : install h i k b = some t) :
    ∃ j u, h.allocate (ObjectBox.functionObject 0) = (j,u) ∧
      ClassDefinition.Defined u i k
        (if b then Descriptor.accessor (some j) none false true else ClassDefinition.method j)
        t := ⟨_,_,rfl,ClassBuild.define_iff.mp ok⟩

theorem derived_iff : derive s which = some z ↔ Derived s which z := by
  constructor
  · intro ok
    obtain ⟨_,free,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,parent,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,cls,ok⟩ := unpack ok
    obtain ⟨_,watch,done⟩ := unpack ok
    cases done
    exact ⟨Option.isNone_iff_eq_none.mp (guarded free),_,_,_,_,_,
      ClassBuild.extends_iff.mp parent,cls,watch,rfl⟩
  · rintro ⟨free,_,_,_,_,_,parent,cls,watch,rfl⟩
    exact repack (x := ()) (by rw [free];rfl) (repack (ClassBuild.extends_iff.mpr parent)
      (repack cls (repack watch rfl)))

theorem changed_iff : setAdd s v = some z ↔ Changed s v z := by
  constructor
  · intro ok
    obtain ⟨⟨r,_⟩,set,done⟩ := unpack ok
    cases r with
    | normal b => cases b <;> cases done;exact ⟨_,set_iff.mpr set,rfl⟩
    | _ => cases done
  · rintro ⟨_,set,rfl⟩;exact repack (set_iff.mp set) rfl

theorem patch_iff : patched s = some z ↔ Patched s z := by
  constructor
  · intro ok;exact ⟨_,_,rfl,changed_iff.mp ok⟩
  · rintro ⟨_,_,eq,ok⟩;cases eq;exact changed_iff.mpr ok

theorem restore_iff : restore s = some z ↔
    ObjectBox.lookup s.heap "originalAdd" = some original ∧ Changed s original z := by
  constructor
  · intro ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases of_decide_eq_true (guarded eq)
    exact ⟨found,changed_iff.mp ok⟩
  · rintro ⟨found,ok⟩
    exact repack found (repack (x := ()) rfl (changed_iff.mpr ok))
end JsProof.Test262.KeyedCombine
