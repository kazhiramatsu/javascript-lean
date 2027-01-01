import FlowEffects
import FlowCallbackEvents
import ObjectArrayDenseMapCreate

/-!
Preconditions and postconditions for pointwise map. A hole is absence
along the entire current prototype chain. A data element may be inherited,
read-only or non-enumerable. The output has its own fresh descriptors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Mapping
open Objects (Object Descriptor Search Found)
open Objects.Arrays (maxLength)
open Objects.Assign (indexKey lengthKey)
open Objects.ArrayCallback.DenseMap (Fresh field)

abbrev Items := Nat → Option Val

def Data (h : Heap) (i : Nat) (k : Key) (x : Val) : Prop :=
  ∃ j w e c, Search h i k h.nodes.length (some ⟨j,.data x w e c⟩)

def Slot (h : Heap) (i k : Nat) : Option Val → Prop
  | none => Search h i (indexKey k) h.nodes.length none
  | some v => Data h i (indexKey k) v

/-- Only facts about the input graph, no premises about executing map.
The default species path does not read any user-defined constructor. -/
structure Source (m : Module) (h : Heap) (i n : Nat) (xs : Items) : Prop where
  ordinary : Module.callableIn m h i = none
  regular : ∀ k, Proxy.barrier h i k = none
  small : n ≤ maxLength
  method : Data h i (key "map") (.object (Module.builtin m 0))
  length : Data h i lengthKey (num n)
  species : isArray h i = false ∨
    (Search h i (key "constructor") h.nodes.length none ∧
     Objects.Prototypes.walk h (Module.arrayProto m) (some i) h.nodes.length = some true)
  slots : ∀ k, k < n → Slot h i k (xs k)

def proto (m : Module) := some (Module.arrayProto m)

def loop (i fn r n : Nat) : Callback.Loop :=
  ⟨Callback.request .map (.object i) [.object fn],i,n,some r⟩

structure Extends (h t : Heap) : Prop where
  nodes : t.nodes.length = h.nodes.length + 1
  tags : t.extra.arrays = h.nodes.length :: h.extra.arrays
  bindings : t.extra.cells = h.extra.cells
  functions : t.extra.closures = h.extra.closures
  bounds : t.extra.bound = h.extra.bound
  privateSlots : t.extra.privateSlots = h.extra.privateSlots
  proxies : t.extra.proxies = h.extra.proxies
  errors : t.extra.errors = h.extra.errors
  keeps : ∀ j o, h.node j = some o → t.node j = some o

structure Output (m : Module) (h t : Heap) (n : Nat) (ys : Items) : Prop where
  preserves : Extends h t
  shape : Fresh t (proto m) h.nodes.length n n
  slots : ∀ k, k < n → field t h.nodes.length k = (ys k).map Descriptor.fresh

variable {h t u : Heap} {i n j k fn : Nat} {key' : Key} {x : Val} {xs : Items}
  {m : Module} {s : World} {sys : Machine}

theorem Data.read (data : Data s.heap i key' x) (plain : Module.callableIn m s.heap i = none)
    (regular : Proxy.barrier s.heap i key' = none) :
    Runs sys (Act.readAt m i key') s (.ok x) s := by
  obtain ⟨_,_,_,_,path⟩ := data
  exact .readFound plain regular path .done

theorem Extends.fresh (h : Heap) (n : Nat) (m : Module) :
    Extends h (ArrayStore.fresh m h n) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ node => Objects.Heap.allocate_preserves node _⟩
  exact List.length_append (as := h.nodes)
    (bs := [Objects.Arrays.build (proto m) n []])

theorem Extends.after (base : Extends h t) (same : u.nodes.length = t.nodes.length)
    (frame : Objects.ArrayCallback.DenseMap.Frame t u h.nodes.length) : Extends h u := by
  refine ⟨same.trans base.nodes,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [frame.1,base.tags]
  · rw [frame.1,base.bindings]
  · rw [frame.1,base.functions]
  · rw [frame.1,base.bounds]
  · rw [frame.1,base.privateSlots]
  · rw [frame.1,base.proxies]
  · rw [frame.1,base.errors]
  · intro j o node
    rw [frame.2 j (Nat.ne_of_lt (Objects.Heap.node_lt node))]
    exact base.keeps _ _ node

theorem Extends.exotic (ext : Extends h t) (i : Nat) :
    Proxy.exotic t i = Proxy.exotic h i := by
  unfold Proxy.exotic Proxy.linked Proxy.link errorAt
  rw [ext.proxies,ext.errors]

theorem Extends.stops (ext : Extends h t) (i : Nat) (k : Key) :
    Proxy.stops t i k = Proxy.stops h i k := by
  unfold Proxy.stops Proxy.linked Proxy.link diagnostics errorAt
  rw [ext.proxies,ext.errors]

theorem Extends.callable (ext : Extends h t) (m : Module) (i : Nat) :
    Module.callableIn m t i = Module.callableIn m h i := by
  unfold Module.callableIn closureAt boundAt
  rw [ext.functions,ext.bounds]

/-- Extending the output array cannot introduce a proxy between the
input and an indexed hit or an absence already established by Search. -/
theorem Extends.parents {key : Key} {budget : Nat} {hit : Option Found}
    (ext : Extends h t) (path : Search h i key budget hit) :
    Proxy.findParent t key (budget+2) (some i) =
      Proxy.findParent h key (budget+1) (some i) := by
  induction path with
  | own node f =>
    rw [Proxy.findParent.eq_3 t,Proxy.findParent.eq_3 h,ext.stops,ext.keeps _ _ node,node]
    dsimp only
    rw [f]
    rfl
  | missing node f p =>
    rw [Proxy.findParent.eq_3 t,Proxy.findParent.eq_3 h,ext.stops,ext.keeps _ _ node,node]
    dsimp only
    rw [p]
    rfl
  | parent node f p _ ih =>
    rw [Proxy.findParent.eq_3 t,Proxy.findParent.eq_3 h,ext.stops,ext.keeps _ _ node,node]
    dsimp only
    rw [p,ih]

theorem Extends.barrier {key : Key} {hit : Option Found}
    (ext : Extends h t) (path : Search h i key h.nodes.length hit) :
    Proxy.barrier t i key = Proxy.barrier h i key := by
  rw [Proxy.barrier,Proxy.barrier,ext.proxies,ext.errors,ext.nodes,ext.parents path]

theorem Extends.slot_path {v : Option Val} (ext : Extends h t) (slot : Slot h i k v) :
    Proxy.barrier t i (indexKey k) = Proxy.barrier h i (indexKey k) := by
  cases v with
  | none => exact ext.barrier slot
  | some x =>
    obtain ⟨_,_,_,_,path⟩ := slot
    exact ext.barrier path

theorem Extends.keepSearch {key : Key} {budget : Nat} {hit : Option Found}
    (ext : Extends h t) (path : Search h i key budget hit) :
    Search t i key (budget+1) hit := by
  induction path with
  | own node f => exact .own (ext.keeps _ _ node) f
  | missing node f p => exact .missing (ext.keeps _ _ node) f p
  | parent node f p _ ih => exact .parent (ext.keeps _ _ node) f p ih

theorem Extends.slot (ext : Extends h t) {v : Option Val} (src : Slot h i k v) :
    Slot t i k v := by
  cases v with
  | none =>
    rw [Slot,ext.nodes]
    exact ext.keepSearch src
  | some x =>
    obtain ⟨j,w,e,c,seen⟩ := src
    refine ⟨j,w,e,c,?_⟩
    rw [ext.nodes]
    exact ext.keepSearch seen

theorem Source.species_run (src : Source m s.heap i n xs) :
    Runs sys (Callback.species m i) s (.ok ()) s := by
  unfold Callback.species
  apply Runs.read
  rw [src.regular]
  change Runs sys (if !isArray s.heap i then _ else _) _ _ _
  split
  · exact .done
  · next yes =>
    rcases src.species with no | ⟨lookup,seen⟩
    · rw [no] at yes; exact False.elim (yes rfl)
    · rw [lookup.run]
      dsimp only
      rw [decide_eq_true seen]
      exact .done

theorem Source.prepared (src : Source m s.heap i n xs)
    (f : (Module.callableAt m fn).isSome = true) :
    Runs sys (Callback.prepare m (Callback.request .map (.object i) [.object fn]))
      s (.ok (loop i fn s.heap.nodes.length n)) {s with heap := ArrayStore.fresh m s.heap n} := by
  have size : Runs sys (Callback.convert (num n)) s
      (.ok (Objects.ArraySearch.truncate (.ofNat n))) s := .done
  rw [Callback.prepare_eq]
  apply Runs.thenDo (a := i) (u := s) .done
  apply Runs.thenDo (src.length.read src.ordinary (src.regular _))
  apply Runs.thenDo size
  rw [Objects.ArraySearch.length_nat (Nat.le_trans src.small (by decide))]
  rw [Callback.ready,Runs.read_iff,Callback.Algorithm.select]
  have yes : Callback.callable m s.heap (Callback.request .map (.object i) [.object fn]).callback = true :=
    Module.static_callable f
  rw [ite_eq_left yes]
  dsimp only [Callback.request,Objects.ArrayCallback.Method.allocation]
  have alloc : Runs sys (Callback.allocate m i n) s (.ok s.heap.nodes.length)
      {s with heap := ArrayStore.fresh m s.heap n} := by
    apply src.species_run.thenDo
    rw [ArrayStore.allocate,ite_eq_left src.small]
    exact .read (.write .done)
  exact alloc.thenDo .done

end JsProof.Flow.Mapping
