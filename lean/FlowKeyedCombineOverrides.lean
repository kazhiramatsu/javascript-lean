import FlowKeyedCombineBound
import FlowLinearChange

/-!
Construct the subclass in its parent heap. Each monitor allocates a
fresh function before defining the property. Patching and restoring add
both use the ordinary receiver-sensitive Set plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedCombineComposition
open Values Objects Flow.Linear KeyedCombine
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedCombine.State} {i j : ObjectId} {v : V} {n : Native}
  {c : Call} {e : KeyedCombine.Expr} {fuel : Nat} {cmd : Cmd}
  {xs ys : List Cmd} {p : KeyedCombine.Program} {strict helpers : Bool}


open AssignmentProperty (Layout)

def install (target : ObjectId) (k : Key) (getter : Bool) : Code World Unit :=
  .read fun h =>
    let (id,t) := h.allocate (ObjectBox.functionObject 0)
    let d := if getter then Descriptor.accessor (some id) none false true
      else ClassDefinition.method id
    .write t (update fun u => ClassBuild.define u target k d)

theorem install_eq (i : ObjectId) (k : Key) (getter : Bool) (h : World) :
    store (install i k getter) h = KeyedCombine.install h i k getter := by
  rw [install,store_read,store_write,update_eq]
  rfl

def monitors (cls : Layout) : Override → Code World Unit
  | .plain => .done ()
  | .species => install cls.ctor (.symbol Symbols.Constant.species.id) true
  | .methods =>
    (install cls.prototype Keyed.sizeKey false).bind fun _ =>
    (install cls.prototype Keyed.hasKey false).bind fun _ =>
    install cls.prototype Keyed.keysKey false

theorem monitors_eq (cls : Layout) (which : Override) (h : World) :
    store (monitors cls which) h = KeyedCombine.monitors h cls which := by
  cases which with
  | plain => rfl
  | species => exact install_eq ..
  | methods =>
    rw [monitors,KeyedCombine.monitors]
    apply store_after (install_eq ..)
    intro t
    apply store_after (install_eq ..)
    intro u
    exact install_eq ..

def derive (which : Override) : Plan Unit :=
  .read fun s =>
  insist s.cls.isNone <|
  fetch (ClassBuild.extendsParent s.heap (KeyedTable.ctor .set)) fun (parent,h) =>
  fetch (ClassBuild.build h "MySet" parent) fun (cls,u) =>
  (isolate u (monitors cls which)).bind fun (_,t) =>
  .write {s with heap := t,cls := some (⟨"MySet",.set⟩,cls)} (.done ())

theorem derive_eq (which : Override) (s : KeyedCombine.State) :
    store (derive which) s = KeyedCombine.derive s which := by
  rw [derive,store_read,store_test,KeyedCombine.derive]
  apply continue_eq; intro _
  apply store_lookup; rintro ⟨parent,h⟩
  apply store_lookup; rintro ⟨cls,u⟩
  dsimp only
  rw [store_bind,isolate_eq,store_effect,monitors_eq]
  cases KeyedCombine.monitors u cls which <;> rfl

def setAdd (v : V) : Plan Unit :=
  .read fun s =>
  (isolate s.heap (KeyedRecordComposition.set (KeyedTable.proto .set)
    (key "add") v s.heap.nodes.length)).bind fun
      | (.normal true,h) => .write {s with heap := h} (.done ())
      | _ => .blocked "cannot write add"

theorem setAdd_eq (v : V) (s : KeyedCombine.State) :
    store (setAdd v) s = KeyedCombine.setAdd s v := by
  rw [setAdd,store_read,store_bind,isolate_eq,KeyedRecordComposition.set_eq,
    KeyedCombine.setAdd]
  dsimp only
  cases Objects.set CompoundAccess.plain.calls s.heap (KeyedTable.proto .set)
      (key "add") v (.object (KeyedTable.proto .set)) s.heap.nodes.length with
  | none => rfl
  | some out =>
    rcases out with ⟨r,h⟩
    cases r with
    | normal b => cases b <;> rfl
    | _ => rfl

def patch : Plan Unit :=
  .read fun s =>
    let (i,h) := s.heap.allocate (ObjectBox.functionObject 0)
    .write {s with heap := h} (setAdd (.object i))

def restore : Plan Unit :=
  .read fun s =>
  fetch (ObjectBox.lookup s.heap "originalAdd") fun v =>
  insist (decide (v = original)) (setAdd v)

theorem patch_eq (s : KeyedCombine.State) :
    store patch s = KeyedCombine.patched s := by
  rw [patch,store_read,store_write,setAdd_eq]
  rfl

theorem restore_eq (s : KeyedCombine.State) :
    store restore s = KeyedCombine.restore s := by
  rw [restore,store_read,KeyedCombine.restore]
  apply store_lookup; intro v
  rw [store_test,setAdd_eq]

end JsProof.Test262.KeyedCombineComposition
