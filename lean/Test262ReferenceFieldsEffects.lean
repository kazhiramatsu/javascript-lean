import Test262ReferenceFieldsTrace

/-!
Any global alias of a changed receiver observes the new own value. Shadowing a writable inherited property leaves every other object unchanged. A call passes the very same allocated identity through its parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceFields
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)
open Objects.Compound

theorem found {h : World} {i k o d} (node : h.node i = some o) (hit : o.own k = some d) :
    Objects.Search h i k h.nodes.length (some ⟨i,d⟩) :=
  (Objects.Search.own (n := 0) node hit).mono
    (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) (Objects.Heap.node_lt node))

theorem binding {h : World} {x g i w e c} (node : h.node 0 = some g)
    (hit : g.own (key x) = some (.data (.object i) w e c)) (strict) :
    read x strict h = some (.object i,h) := by
  have lookup := found node hit
  have present : Objects.search h 0 (.string (context x strict).name) h.nodes.length =
      some (some ⟨0,.data (.object i) w e c⟩) := lookup.run
  have has : Env.has (context x strict) h globalScope = some (.normal true,h) := by
    rw [globalScope,Env.has,present]
    rfl
  have fetched : Env.getBinding (context x strict) h 0 = some (.normal (.object i),h) := by
    have value : Objects.get (context x strict).calls h 0 (.string (context x strict).name)
        (.object 0) h.nodes.length = some (.normal (.object i),h) :=
      Objects.get_iff.mp ⟨_,lookup,.data⟩
    rw [Env.getBinding,present,value]
    rfl
  apply WithEval.fetch_iff.mpr
  refine ⟨h,.found has,?_⟩
  rw [globalScope,Env.read,fetched]
  rfl

theorem alias {h : World} {g x i o v w e c} {k : Label}
    (different : 0 ≠ i) (globals : h.node 0 = some g)
    (hit : g.own (key x) = some (.data (.object i) w e c))
    (node : h.node i = some o) (strict) :
    let t := h.setNode i (o.put k.key (.fresh v))
    view strict t x k = some (v,t) := by
  have global := (Objects.Heap.node_setNode_other h different (o.put k.key (.fresh v))).trans globals
  have fresh := found (Objects.Heap.node_setNode node (o.put k.key (.fresh v)))
    (Objects.Object.own_put ..)
  have loc : location strict _ (.name x) = some (i,_) :=
    repack (binding global hit strict) rfl
  exact repack loc (get_iff.mpr ⟨_,fresh,.data⟩)

theorem shadow {h : World} {i o inherited k v e c} (node : h.node i = some o)
    (fresh : o.own k = none) (ext : o.extensible = true)
    (via : Objects.Search h i k h.nodes.length
      (some ⟨inherited,.data v true e c⟩)) (new : V) :
    let t := h.setNode i (o.put k (.fresh new))
    get h i k = some (v,h) ∧ write h i k new = some t ∧
    get t i k = some (new,t) ∧
    ∀ j, j ≠ i → t.node j = h.node j := by
  have after := found (Objects.Heap.node_setNode node (o.put k (.fresh new)))
    (Objects.Object.own_put ..)
  exact ⟨get_iff.mpr ⟨_,via,.data⟩,write_iff.mpr ⟨_,via,.data (.create node fresh ext)⟩,
    get_iff.mpr ⟨_,after,.data⟩,fun _ ne => Objects.Heap.node_setNode_other _ ne _⟩

theorem parameter {strict h arg u w i t}
    (callee : read "populateAge" strict h = some (.object 5,u))
    (actual : read arg strict u = some (.object i,w))
    (wrote : CheckedSet w i (key "age") (num 50) t) :
    call strict h arg = some t :=
  repack callee (repack actual (repack rfl (write_iff.mpr wrote)))

end JsProof.Test262.ReferenceFields
