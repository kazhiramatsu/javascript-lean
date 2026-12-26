import ObjectAssign

/-! Key snapshots, descriptor rechecks and the boundary of a committed
prefix. All equations include the exact state returned by the last
internal method, including a proxy-like operation that changes state and
then reports false. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Assign
variable {S A B : Type} {ops : Ops S} {h h₁ h₂ h₃ : Heap S} {i j : ObjectId}
  {k : Key} {d : Option Descriptor} {v error : Value} {keys : List Key}

theorem snapshot (i : ObjectId) (listed : ops.keys h j = some (.normal keys,h₁)) :
    (copyObject i j).run ops h =
      ((each (copyKey i j) keys).run ops h₁).map (Trace.prepend [.keys j (.normal keys)]) := by
  simp only [copyObject,Plan.run,Request.invoke,Request.record,listed]

theorem keys_thrown (i : ObjectId)
    (stop : ops.keys h j = some (.throwValue error,h₁)) :
    (copyObject i j).run ops h = some ⟨.throwValue error,h₁,[.keys j (.throwValue error)]⟩ := by
  simp only [copyObject,Plan.run,Request.invoke,Request.record,stop]

theorem own_thrown (i : ObjectId)
    (stop : ops.own h j k = some (.throwValue error,h₁)) :
    (copyKey i j k).run ops h = some ⟨.throwValue error,h₁,[.own j k (.throwValue error)]⟩ := by
  simp only [copyKey,Plan.run,Request.invoke,Request.record,stop]

theorem skip_key (i : ObjectId) (found : ops.own h j k = some (.normal d,h₁))
    (skip : d.any Descriptor.enumerable = false) :
    (copyKey i j k).run ops h = some ⟨.normal (),h₁,[.own j k (.normal d)]⟩ := by
  simp only [copyKey,Plan.run,Request.invoke,Request.record,found,afterOwn,skip,
    Bool.false_eq_true,ite_false,Option.map_some,Trace.prepend,List.append_nil]

theorem read_thrown (i : ObjectId) (found : ops.own h j k = some (.normal d,h₁))
    (visible : d.any Descriptor.enumerable = true)
    (stop : ops.read h₁ j k = some (.throwValue error,h₂)) :
    (copyKey i j k).run ops h = some ⟨.throwValue error,h₂,
      [.own j k (.normal d),.read j k (.throwValue error)]⟩ := by
  simp only [copyKey,Plan.run,Request.invoke,Request.record,found,afterOwn,visible,
    ite_true,stop,Option.map_some,Trace.prepend]
  rfl

def strict : Completion Bool → Completion Unit
  | .normal true => .normal ()
  | .normal false | .typeError => .typeError
  | .throwValue e => .throwValue e

theorem key_write {result : Completion Bool}
    (found : ops.own h j k = some (.normal d,h₁))
    (visible : d.any Descriptor.enumerable = true)
    (read : ops.read h₁ j k = some (.normal v,h₂))
    (write : ops.write h₂ i k v = some (result,h₃)) :
    (copyKey i j k).run ops h = some ⟨strict result,h₃,
      [.own j k (.normal d),.read j k (.normal v),.write i k v result]⟩ := by
  cases result with
  | normal accepted =>
    cases accepted <;>
      simp only [copyKey,Plan.run,Request.invoke,Request.record,found,afterOwn,visible,
        ite_true,read,write,requireWrite,Option.map_some,Trace.prepend,strict] <;> rfl
  | _ =>
    simp only [copyKey,Plan.run,Request.invoke,Request.record,found,afterOwn,visible,
      ite_true,read,write,Option.map_some,Trace.prepend,strict]
    rfl

-- The suffix cannot influence the failure, even if later keys would call
-- setters, delete existing entries or throw a different exception.
theorem key_stop {front back : List Key} {prior observed : List Event}
    {failure : Completion Unit}
    (before : (each (copyKey i j) front).run ops h = some ⟨.normal (),h₁,prior⟩)
    (stop : (copyKey i j k).run ops h₁ = some ⟨failure,h₂,observed⟩)
    (abrupt : failure ≠ .normal ()) :
    (each (copyKey i j) (front ++ k :: back)).run ops h =
      some ⟨failure,h₂,prior ++ observed⟩ := by
  rw [each_append,before,follow,each,Plan.run_bind,stop]
  cases failure with
  | normal x => cases x; exact False.elim (abrupt rfl)
  | _ => rfl

theorem next_key {front back : List Key} {prior : List Event}
    (before : (each (copyKey i j) front).run ops h = some ⟨.normal (),h₁,prior⟩) :
    (each (copyKey i j) (front ++ k :: back)).run ops h =
      (follow ((copyKey i j k).run ops h₁)
        (fun _ rest => (each (copyKey i j) back).run ops rest)).map (Trace.prepend prior) := by
  rw [each_append,before,follow,each,Plan.run_bind]

end JsProof.Objects.Assign
