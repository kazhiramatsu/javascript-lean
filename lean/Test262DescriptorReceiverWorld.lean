import Test262DescriptorView

/-! Descriptor carrier projections. The hidden allocator for a fresh
ordinary function only creates a new object with Function.prototype
as its prototype. The scope checker prevents all calls to this object,
callability observations and reads of function or array metadata.
Callable getter and setter values still use actual Script closures. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorReceiver
open Objects
open Objects.Properties (Field Fetch Fields consume)
open DescriptorScripts (Store normalObject hooks prototypeKey construct)
open DescriptorView (Family)

def functionTarget := "#.Function"
def functionSource := "#Function"
def functionPrototype := DescriptorView.realm.nodes.length
def factory := functionPrototype + 1

def allocator : Object :=
  normalObject.put prototypeKey (.data (.object functionPrototype) false false false)

def realm : Store :=
  let h := DescriptorView.realm
  let bindings := [(functionSource,Objects.Value.object factory),
                   (functionTarget,Objects.Value.object functionPrototype)]
  ⟨h.nodes ++ [normalObject,allocator],
   {h.extra with
     locals := bindings ++ h.extra.locals
     functions := (factory,.empty) :: h.extra.functions}⟩

def projected : Object := {prototype := some functionPrototype}

structure Ready (h : Store) : Prop where
  localFunction : DescriptorScripts.localFunction h functionSource = some (factory,.empty)
  constructorNode : h.node factory = some allocator
  ordinary : DescriptorScripts.ordinary h functionPrototype = true

theorem ready : Ready realm := ⟨rfl,rfl,rfl⟩

theorem identity :
    DescriptorScripts.lookup realm functionTarget = some (.object functionPrototype) ∧
    realm.node functionPrototype = some normalObject ∧
    DescriptorView.globalId < functionPrototype := ⟨rfl,rfl,by decide⟩

theorem preserves_array : DescriptorView.Ready realm .array := ⟨rfl,rfl,rfl⟩

theorem create {h : Store} (r : Ready h) :
    construct h functionSource =
      some (.normal (.object h.nodes.length),(h.allocate projected).2) := by
  rw [construct,r.localFunction]
  dsimp only [bind,Option.bind]
  rw [r.constructorNode]
  have own : allocator.own prototypeKey =
      some (.data (.object functionPrototype) false false false) := rfl
  dsimp only [bind,Option.bind]
  rw [own]
  dsimp only [bind,Option.bind]
  rw [r.ordinary]
  rfl

theorem fresh {h : Store} (r : Ready h) :
    ∃ i t, construct h functionSource = some (.normal (.object i),t) ∧
      h.node i = none ∧ t.node i = some projected ∧
      ∀ j o, h.node j = some o → t.node j = some o :=
  ⟨_,_,create r,h.allocate_fresh projected,h.node_allocate projected,
    fun _ _ old => Heap.allocate_preserves old _⟩

theorem inherited {h : Store} {attr : Field}
    (receiver : h.node i = some projected)
    (parent : Search h functionPrototype attr.key n hit) :
    Search h i attr.key (n+1) hit :=
  .parent receiver rfl rfl parent

theorem inherited_data {h : Store} {attr : Field}
    (receiver : h.node i = some projected)
    (parent : Search h functionPrototype attr.key n (some ⟨j,.data v w e c⟩)) (d : Fields) :
    Fetch hooks i (n+1) h d attr (consume hooks d attr (.normal v,h)) :=
  .read (inherited receiver parent) .data

theorem own_data {h : Store} {attr : Field} (found : h.node i = some o)
    (hit : o.own attr.key = some (.data v w e c)) (d : Fields) :
    Fetch hooks i (n+1) h d attr (consume hooks d attr (.normal v,h)) :=
  .read (.own found hit) .data

theorem untouched_fields (o : Object) (k : Key) (v : Descriptor)
    (hidden : ∀ f : Field, f.key ≠ k) :
    Objects.Properties.View.Matches (o.put k v) o :=
  ⟨rfl,fun f => Object.own_put_other _ (hidden f) _⟩

end JsProof.Test262.DescriptorReceiver
