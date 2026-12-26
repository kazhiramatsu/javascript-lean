import ObjectProxySet
import ObjectAssignOrdinary

/-! A proxy-capable implementation of the internal methods consumed by
Object.assign. Keys are passed through in the exact order reported by
the trap. Descriptor failures and writes that report false retain their
effects even when Object.assign stops. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Proxies
variable {S : Type}

def methods (hooks : Hooks S) (call : Calls S) (box : Assign.Boxing S := Assign.noBox) :
    Assign.Ops S where
  box := box
  keys := keys hooks
  own := own hooks
  read := fun h i k => get hooks call h i k (.object i)
  write := fun h i k v => reflectSet hooks call h (.object i) k v

theorem inert_methods (call : Calls S) (box : Assign.Boxing S) :
    methods inert call box = Assign.ordinary call box := rfl

variable {hooks : Hooks S} {h h' after h₁ h₂ h₃ : Heap S} {i j t handler f : ObjectId}
  {k : Key} {report : Report} {err v : Value} {o : Object} {d : Option Descriptor}
  {call : Calls S} {box : Assign.Boxing S}

theorem own_normal (proxy : hooks.link h i = .live t handler) (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler .own = (.normal (some f),h'))
    (result : hooks.own h' f handler t k = (.normal report,after)) (node : after.node t = some o) :
    own hooks h i k = finishReport hooks k o after report := by
  rw [own,trapped_after_lookup proxy base chosen,result]
  simp only [Outcome.bind,node]
  rfl

theorem own_thrown (proxy : hooks.link h i = .live t handler) (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler .own = (.normal (some f),h'))
    (failure : hooks.own h' f handler t k = (.throwValue err,after)) :
    own hooks h i k = some (.throwValue err,after) := by
  rw [own,trapped_after_lookup proxy base chosen,failure]
  rfl

theorem key_order {xs : List Key} (proxy : hooks.link h j = .live t handler)
    (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler .keys = (.normal (some f),h'))
    (result : hooks.keys h' f handler t = (.normal xs,after)) (node : after.node t = some o)
    (allowed : honorsKeys o xs = true) (call : Calls S) (box : Assign.Boxing S) (i : ObjectId) :
    (Assign.copyObject i j).run (methods hooks call box) h =
      ((Assign.each (Assign.copyKey i j) xs).run (methods hooks call box) after).map
        (Assign.Trace.prepend [.keys j (.normal xs)]) := by
  apply Assign.snapshot
  change keys hooks h j = _
  rw [keys_normal proxy base chosen result node,checked,ite_eq_left allowed]

theorem rejected_keys {xs : List Key} (proxy : hooks.link h j = .live t handler)
    (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler .keys = (.normal (some f),h'))
    (result : hooks.keys h' f handler t = (.normal xs,after)) (node : after.node t = some o)
    (bad : honorsKeys o xs = false) (call : Calls S) (box : Assign.Boxing S) (i : ObjectId) :
    (Assign.copyObject i j).run (methods hooks call box) h =
      some ⟨.typeError,after,[.keys j .typeError]⟩ := by
  have stop := keys_normal proxy base chosen result node
  rw [checked,bad,ite_eq_right Bool.false_ne_true] at stop
  simp only [Assign.copyObject,Assign.Plan.run,Assign.Request.invoke,
    Assign.Request.record,methods,stop]

theorem own_abrupt (proxy : hooks.link h j = .live t handler) (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler .own = (.normal (some f),h'))
    (failure : hooks.own h' f handler t k = (.throwValue err,after))
    (call : Calls S) (box : Assign.Boxing S) (i : ObjectId) :
    (Assign.copyKey i j k).run (methods hooks call box) h =
      some ⟨.throwValue err,after,[.own j k (.throwValue err)]⟩ :=
  Assign.own_thrown i (ops := methods hooks call box) (own_thrown proxy base chosen failure)

theorem assign_refusal (found : own hooks h j k = some (.normal d,h₁))
    (visible : d.any Descriptor.enumerable = true)
    (read : get hooks call h₁ j k (.object j) = some (.normal v,h₂))
    (refused : reflectSet hooks call h₂ (.object i) k v = some (.normal false,h₃))
    (box : Assign.Boxing S) :
    (Assign.copyKey i j k).run (methods hooks call box) h =
      some ⟨.typeError,h₃,[.own j k (.normal d),.read j k (.normal v),
        .write i k v (.normal false)]⟩ :=
  Assign.key_write (ops := methods hooks call box) found visible read refused

theorem committed_refusal {prior : List Assign.Event} {front back : List Key}
    (before : (Assign.each (Assign.copyKey i j) front).run (methods hooks call box) h' =
      some ⟨.normal (),h,prior⟩)
    (found : own hooks h j k = some (.normal d,h₁))
    (visible : d.any Descriptor.enumerable = true)
    (read : get hooks call h₁ j k (.object j) = some (.normal v,h₂))
    (refused : reflectSet hooks call h₂ (.object i) k v = some (.normal false,h₃)) :
    (Assign.each (Assign.copyKey i j) (front ++ k :: back)).run (methods hooks call box) h' =
      some ⟨.typeError,h₃,prior ++ [.own j k (.normal d),.read j k (.normal v),
        .write i k v (.normal false)]⟩ :=
  Assign.key_stop before (assign_refusal found visible read refused box) (fun eq => by cases eq)

end JsProof.Objects.Proxies
