import Test262IntlDurationStylesRealm

/-!
Run the style-conflict loops on one options object. Set ordinary writable properties or create them on the empty prototype chain. A failing constructor first allocates an instance whose result is discarded and leaves the previously edited options object intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationStyles
open Values Objects


open Intl.Duration (Store Axis)
open Intl.Duration.Styles
open Intl.Digits.Access (Plain put literal added)
open Intl.Options (field)
open IntlBrand (r)
open IntlUnboundMethods (ops tagged)

def ctor := IntlBrand.function.put ConstructorRealm.protoKey
  (.data (.object r.holder) false false false)
def start := (service.frame.allocate (literal [])).2
def index := service.frame.nodes.length

structure Ready (h : Store) (o : Object) : Prop where
  node : h.node index = some o
  root : h.node 0 = some {}
  target : h.node r.ctor = some ctor
  plain : Plain o
  extensible : o.extensible = true

def trial (h : Store) := (h.allocate tagged).2
def edit (o : Object) (k : Axis) (v : Form) := put o (k.name,text v.name)
def write (h : Store) (o : Object) (k : Axis) (v : Form) := h.setNode index (edit o k v)

theorem initial : Ready start (literal []) :=
  ⟨rfl,rfl,rfl,Intl.Digits.Access.plain _,rfl⟩

variable {h : Store} {o : Object}

theorem Ready.edited (ok : Ready h o) (k : Axis) (v : Form) :
    Ready (write h o k v) (edit o k v) :=
  ⟨Heap.node_setNode ok.node _,
    (Heap.node_setNode_other h (show 0 ≠ index by decide) _).trans ok.root,
    (Heap.node_setNode_other h (show r.ctor ≠ index by decide) _).trans ok.target,
    added ok.plain _,ok.extensible⟩

theorem Ready.editSet (ok : Ready h o) (k : Axis) (v : Form) (call : Calls Unit) :
    set call h index (field k.name) (text v.name) (.object index) 2 =
      some (.normal true,write h o k v) := by
  rcases ok.plain.2 (field k.name) with free | ⟨old,own⟩
  · have miss : Search h index (field k.name) 2 none :=
      .parent ok.node free ok.plain.1 (.missing ok.root rfl rfl)
    rw [Objects.set,miss.run]
    change writeData h (field k.name) _ (.object index) = _
    rw [writeData,ok.node]
    dsimp only
    rw [Object.replacement,free]
    dsimp only
    rw [ok.extensible]
    rfl
  · have hit : Search h index (field k.name) 2 (some ⟨index,.fresh old⟩) := .own ok.node own
    rw [Objects.set,hit.run]
    change writeData h (field k.name) _ (.object index) = _
    rw [writeData,ok.node]
    dsimp only
    rw [Object.replacement,own];rfl

theorem Ready.allocated (ok : Ready h o) :
    Intl.instanceAt ops (fun _ => r.holder) r.ctor h = some (.normal h.nodes.length,trial h) := by
  have read : Get ops.calls h r.ctor ConstructorRealm.protoKey (.object r.ctor) ops.fuel
      (.normal (.object r.holder),h) :=
    ⟨_,.own ok.target (Object.own_put _ _ _),.data⟩
  rw [Intl.instanceAt,ConstructorRealm.own_object read];rfl

theorem Ready.kept (ok : Ready h o) : Ready (trial h) o :=
  ⟨Heap.allocate_preserves ok.node _,Heap.allocate_preserves ok.root _,
    Heap.allocate_preserves ok.target _,ok.plain,ok.extensible⟩

end JsProof.Test262.IntlDurationStyles
