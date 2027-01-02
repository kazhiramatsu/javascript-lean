import JModelArrayIndexSetter

/-!
A helper may change the value and then restore it. The array record,
including creation order, and the entire heap are restored exactly.
The first write may either allocate a new property or update an old one.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IndexSetter
open Objects Test262
open ArrayLengthRestore (Memory)
variable {p : ArrayWritableProbe.Program} {h t u z : Memory} {v w : Objects.Value}

def patched (k : Key) (d : Descriptor) (rows : List (Key × Descriptor)) :=
  (({properties := rows} : Object).put k d).properties

theorem patch_patch (k : Key) (d e : Descriptor) (rows : List (Key × Descriptor)) :
    patched k e (patched k d rows) = patched k e rows := by
  have cons (a : Descriptor) (q : Key) (f : Descriptor) (rows : List (Key × Descriptor)) :
      patched k a ((q,f) :: rows) =
        if k = q then (q,a) :: rows else (q,f) :: patched k a rows := rfl
  induction rows with
  | nil =>
    change patched k e [(k,d)] = [(k,e)]
    rw [cons,ite_eq_left rfl]
  | cons head tail ih =>
    obtain ⟨q,f⟩ := head
    by_cases eq : k = q
    · rw [cons,ite_eq_left eq,cons,ite_eq_left eq,cons,ite_eq_left eq]
    · rw [cons,ite_eq_right eq,cons,ite_eq_right eq,ih,cons,ite_eq_right eq]

theorem overwrite (h : Memory) (i : ObjectId) (o : Object) (k : Key) (d e : Descriptor) :
    (h.setNode i (o.put k d)).setNode i ((o.put k d).put k e) = h.setNode i (o.put k e) := by
  have replace : (o.put k d).put k e = o.put k e :=
    congrArg (fun rows => {o with properties := rows}) (patch_patch k d e o.properties)
  rw [replace]
  unfold Heap.setNode
  dsimp only
  rw [List.set_set]

theorem again {o : Object} {e c : Bool} (node : h.node 1 = some o)
    (slot : o.own p.key = some ArrayWritableProbe.accessor) (ne : p.key ≠ p.back)
    (first : t = h.setNode 1 (o.put p.back (.data v true e c)))
    (step : Through p w t u) :
    u = h.setNode 1 (o.put p.back (.data w true e c)) := by
  cases first
  have here := Heap.node_setNode node (o.put p.back (.data v true e c))
  have own : Own p (h.setNode 1 (o.put p.back (.data v true e c))) :=
    ⟨_,here,(o.own_put_other ne _).trans slot⟩
  have runs := ArrayIndexVM.write_iff.mp ((backing own).mp step)
  have present := o.own_put p.back (.data v true e c)
  have update : Set ArraySize.inert (h.setNode 1 (o.put p.back (.data v true e c)))
      1 p.back w (.object 1) 4 (.normal true,h.setNode 1 (o.put p.back (.data w true e c))) := by
    rw [← overwrite h 1 o p.back (.data v true e c) (.data w true e c)]
    exact ⟨_,.own here present,.data (.replace here present)⟩
  cases Option.some.inj ((Objects.set_iff.mp runs).symm.trans (Objects.set_iff.mp update))
  rfl

theorem restored (start : Own p h) (assign : Through p v h t) (trial : Through p w t u)
    (undo : Through p v u z) : z = t := by
  obtain ⟨o,_,_,node,slot,ne,first⟩ := changed start assign
  have middle := again node slot ne first trial
  exact (again node slot ne middle undo).trans first.symm

end JsProof.JSCert.Registered.IndexSetter
