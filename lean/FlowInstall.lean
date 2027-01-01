import FlowLiteral

/-!
Installing accessors through a JavaScript object literal. Both names are
looked up as expressions in the allocated world. A missing field needs a
proof of absence down to the end of the prototype chain.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow
open Objects (Object Descriptor)
open Objects.Properties (Field Fields)

structure Vacant (m : Module) (h : Heap) (i : Nat) (o : Object) (k : Key) : Prop where
  ordinary : Module.callableIn m h i = none
  distinct : i ≠ 0
  node : h.node i = some o
  absent : o.own k = none
  extensible : o.extensible = true
  plain : isArray h i = false
  regular : Proxy.exotic h i = false

variable {m : Module} {sys : Machine} {s t : World} {h : Heap} {o : Object}
  {i g p : Nat} {k : Key} {d : Fields} {getter setter : Expr}

theorem Vacant.extend (slot : Vacant m h i o k) (a : Object) :
    Vacant m (h.allocate a).2 i o k :=
  { slot with node := Objects.Heap.allocate_preserves slot.node a }

theorem Vacant.after (slot : Vacant m h i o k) (next : Descriptor) :
    Own m (updateOwn h i o k next) i (o.put k next) k next :=
  ⟨slot.ordinary,Objects.Heap.node_setNode slot.node _,o.own_put k next,slot.plain,slot.regular⟩

theorem Vacant.install (slot : Vacant m s.heap i o k) (valid : d.valid = true) :
    Runs sys (Defs.install m i k d) s (.ok (.object i))
      {s with heap := updateOwn s.heap i o k d.complete} := by
  have supported : (decide (i = 0) && Act.hiddenRootKey k || Module.opaqueFunction m s.heap i) = false := by
    rw [decide_eq_false slot.distinct,Module.opaqueFunction,slot.ordinary]
    rfl
  apply (Defs.install_iff supported slot.plain slot.regular).mpr
  have success : Objects.Properties.Applied o k d (o.put k d.complete) := by
    apply Objects.Properties.define_iff.mp
    rw [Objects.Properties.define,Objects.Properties.validate.eq_def,slot.absent,slot.extensible,valid]
    simp only [↓reduceIte,Option.map_some,Objects.Properties.install,slot.absent,
      reduceCtorEq]
  exact ⟨.normal (.object i),_,.write slot.node success,rfl,rfl⟩

namespace Access
def pair (g p : Nat) : Object :=
  (blank.put Field.getter.key (.fresh (.object g))).put Field.setter.key (.fresh (.object p))
def fields (g p : Nat) : Fields := {getter := some (some g),setter := some (some p)}
def attr (getter setter : Expr) := Expr.record [
  (some (.lit (keyValue Field.getter.key)),getter),
  (some (.lit (keyValue Field.setter.key)),setter)]

theorem literal (first : needsClassName getter = false)
    (second : needsClassName setter = false)
    (load : Runs sys (eval m getter) (extend s blank) (.ok (.object g)) (extend s blank))
    (save : let u := extend s (blank.put Field.getter.key (.fresh (.object g)))
       Runs sys (eval m setter) u (.ok (.object p)) u) :
    Runs sys (eval m (attr getter setter)) s (.ok (.object s.heap.nodes.length)) (extend s (pair g p)) := by
  apply Runs.literal
  exact Runs.field _ first load (Runs.field _ second save .done)

theorem convert (ext : Extension m s.heap) (first : Defs.callable m s.heap g = true)
    (second : Defs.callable m s.heap p = true) :
    Runs sys (Defs.toFields m (.object s.heap.nodes.length))
      (extend s (pair g p)) (.ok (fields g p)) (extend s (pair g p)) := by
  let a := pair g p
  let z := extend s a
  let j := s.heap.nodes.length
  have ordinary : Module.callableIn m z.heap j = none := ext.freshObject a
  have node : z.heap.node j = some a := s.heap.node_allocate a
  have regular : Proxy.exotic z.heap j = false := ext.regular j
  have get : Own m z.heap j a Field.getter.key (.fresh (.object g)) := ⟨ordinary,node,rfl,ext.untagged,regular⟩
  have put : Own m z.heap j a Field.setter.key (.fresh (.object p)) := ⟨ordinary,node,rfl,ext.untagged,regular⟩
  have missing (f : Field) (absent : a.own f.key = none) :
      Runs sys (Defs.fetch m j {} f) z (.ok {}) z :=
    Defs.skip (Proxy.clear_path (h := z.heap) ext.noProxies ext.noErrors _ _) (Extension.field_absent (s := s) ext rfl absent)
  change Runs sys (Defs.toFields m (.object j)) z _ z
  rw [Defs.toFields,Runs.read_iff,Defs.callable,ordinary]
  apply Defs.convert_iff.mpr
  refine .next (missing .enumerable rfl) (.next (missing .configurable rfl)
    (.next (missing .value rfl) (.next (missing .writable rfl)
      (.next (u := z) (e := {getter := some (some g)}) ?_ (.next ?_ (.done rfl))))))
  · apply Defs.read (x := .object g) get.path get.lookup .done
    have first : Defs.callable m z.heap g = true := first
    rw [Field.fill,Objects.Properties.functionId,first]; rfl
  · apply Defs.read (x := .object p) put.path put.lookup .done
    have second : Defs.callable m z.heap p = true := second
    rw [Field.fill,Objects.Properties.functionId,second]; rfl

def installed (h : Heap) (i : Nat) (o : Object) (k : Key) (g p : Nat) :=
  updateOwn (h.allocate (pair g p)).2 i o k (.accessor (some g) (some p) false false)

theorem define (ext : Extension m s.heap) (slot : Vacant m s.heap i o k)
    (first : Defs.callable m s.heap g = true) (second : Defs.callable m s.heap p = true) :
    Runs sys (Defs.one m (.object i) (keyValue k) (.object s.heap.nodes.length))
      (extend s (pair g p)) (.ok (.object i)) {s with heap := installed s.heap i o k g p} := by
  rw [Defs.one,Act.toKey,staticKey]
  apply (convert (s := s) ext first second).thenDo
  exact Vacant.install (s := extend s (pair g p)) (d := fields g p) (slot.extend _) rfl

end Access
end JsProof.Flow
