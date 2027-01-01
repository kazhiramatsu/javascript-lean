import FlowFunctionData
import FlowUpdates

/-!
Lift ordinary deletion into the shared machine, in both directions.
The post-state never changes bindings, closure code, the array registry
or the receiver's prototype. Keys other than the deleted one survive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Descriptor Object)
open Objects.Deletion (Removed remove remove_iff)

def deletionReply : Bool → Reply
  | true => .ok (flag true)
  | false => .error .typeError

variable {sys : Machine} {m : Module} {s t u z : World} {h : Heap} {i : Nat}
  {k : Key} {o : Object} {d : Descriptor} {out : Reply} {b : Bool}
  {e a : Expr} {x raw : Val} {fn : Closure}

theorem Runs.deleteAt (regular : Proxy.exotic s.heap i = false)
    (available : Act.canDelete m s.heap i k = true)
    (removed : Removed s.heap i k (.normal b,h)) :
    Runs sys (Act.deleteAt m i k) s (deletionReply b) {s with heap := h} := by
  rw [Act.deleteAt,Runs.read_iff,regular,ite_eq_right (by decide : ¬ false = true),
    ite_eq_left available,remove_iff.mpr removed]
  cases b <;> exact .write .done

theorem Runs.deleteAt_iff (regular : Proxy.exotic s.heap i = false) :
    Runs sys (Act.deleteAt m i k) s out t ↔
      Act.canDelete m s.heap i k = true ∧
      ∃ b h, Removed s.heap i k (.normal b,h) ∧
        out = deletionReply b ∧ t = {s with heap := h} := by
  constructor
  · intro ran
    rw [Act.deleteAt,Runs.read_iff,regular,ite_eq_right (by decide : ¬ false = true)] at ran
    split at ran
    · rename_i valid
      refine ⟨valid,?_⟩
      cases step : remove s.heap i k with
      | none => rw [step] at ran; cases ran
      | some result =>
        have ok := remove_iff.mp step
        have normal : ∃ b h, result = (.normal b,h) := by
          cases ok <;> exact ⟨_,_,rfl⟩
        obtain ⟨b,h,rfl⟩ := normal
        rw [step] at ran
        refine ⟨b,h,ok,?_⟩
        cases b <;> cases ran with
        | write done => cases done; exact ⟨rfl,rfl⟩
    · cases ran
  · rintro ⟨valid,_,_,step,rfl,rfl⟩
    exact .deleteAt regular valid step

theorem Runs.deleteSuccess (regular : Proxy.exotic s.heap i = false)
    (ok : Runs sys (Act.deleteAt m i k) s (.ok x) t) :
    x = flag true ∧ Removed s.heap i k (.normal true,t.heap) ∧
    t.frames = s.frames ∧ t.receiver = s.receiver ∧ t.heap.extra = s.heap.extra ∧
    (∀ j, j ≠ i → t.heap.node j = s.heap.node j) ∧
    ∃ before after, s.heap.node i = some before ∧ t.heap.node i = some after ∧
      after.own k = none ∧ after.prototype = before.prototype ∧
      after.extensible = before.extensible ∧ ∀ q, q ≠ k → after.own q = before.own q := by
  obtain ⟨_,b,h,removed,reply,rfl⟩ := (Runs.deleteAt_iff regular).mp ok
  cases b <;> cases reply
  refine ⟨rfl,removed,rfl,rfl,?_,fun _ ne => (removed.frame ne).1,removed.gone⟩
  cases removed <;> rfl

theorem Runs.deleteFailure (regular : Proxy.exotic s.heap i = false)
    (ok : Runs sys (Act.deleteAt m i k) s (.error err) t) :
    err = .typeError ∧ t = s ∧
    ∃ before desc, s.heap.node i = some before ∧ before.own k = some desc ∧
      desc.configurable = false := by
  obtain ⟨_,b,h,removed,reply,rfl⟩ := (Runs.deleteAt_iff regular).mp ok
  cases b <;> cases reply
  obtain ⟨rfl,locked⟩ := removed.denied
  exact ⟨rfl,rfl,locked⟩

theorem Runs.deleteRef (ref : Runs sys (evaluate m e) s (.ok (.ref (.member x raw))) u)
    (step : Runs sys (Act.deleteMember m x raw) u out t) :
    Runs sys (eval m (.delete e)) s out t := by
  exact Runs.evalOperand (k := Operand.delete m) (by rw [evaluate]) ref step

theorem Runs.deleteKey (converted : propertyKey raw = some k)
    (removed : Runs sys (Act.deleteAt m i k) s out t) :
    Runs sys (Act.deleteMember m (.object i) raw) s out t := by
  rw [Act.deleteMember.eq_def]
  dsimp only
  rw [Act.toKey,converted]
  exact removed

theorem Runs.deleteProperty (base : Runs sys (eval m a) s (.ok (.object i)) u)
    (removed : Runs sys (Act.deleteAt m i k) u out t) :
    Runs sys (eval m (.delete (.get a k))) s out t :=
  (base.memberRef k).deleteRef (Runs.deleteKey (staticKey _) removed)

theorem Runs.deleteIndex (base : Runs sys (eval m a) s (.ok (.object i)) u)
    (index : Runs sys (eval m e) u (.ok raw) z)
    (converted : propertyKey raw = some k)
    (removed : Runs sys (Act.deleteAt m i k) z out t) :
    Runs sys (eval m (.delete (.index a e))) s out t :=
  (base.indexRef index).deleteRef (Runs.deleteKey converted removed)

theorem Runs.deleteValue (value : Runs sys (evaluate m e) s (.ok (.value x)) t) :
    Runs sys (eval m (.delete e)) s (.ok (flag true)) t := by
  apply Runs.value
  rw [evaluate]
  exact value.thenDo .done

theorem Runs.deleteAbrupt (bad : Runs sys (evaluate m e) s (.error err) t) :
    Runs sys (eval m (.delete e)) s (.error err) t := by
  rw [eval,force,evaluate]
  exact bad.aborted.aborted

theorem Own.delete (hit : Own m s.heap i o k d)
    (visible : Act.omittedOwn m i k = false) (cfg : d.configurable = true) :
    Runs sys (Act.deleteAt m i k) s (.ok (flag true))
      {s with heap := s.heap.setNode i (o.erase k)} := by
  apply Runs.deleteAt (b := true) hit.regular _ (.erase hit.node hit.field cfg)
  rw [Act.canDelete,Module.opaqueFunction,hit.ordinary,visible]
  rfl

theorem FunctionField.delete (hit : FunctionField m s.heap i o k d fn)
    (visible : Act.omittedOwn m i k = false) (cfg : d.configurable = true) :
    Runs sys (Act.deleteAt m i k) s (.ok (flag true))
      {s with heap := s.heap.setNode i (o.erase k)} := by
  apply Runs.deleteAt (b := true) hit.regular _ (.erase hit.node hit.field cfg)
  rw [Act.canDelete,hit.visible,visible]
  rfl

end JsProof.Flow
