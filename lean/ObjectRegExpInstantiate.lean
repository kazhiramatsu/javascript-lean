import ObjectRegExpReuse
import ObjectRegExpRecompileOrder
import ObjectAssignPlan

/-! ECMA-262 (2025) §§22.2.3.2–3, 22.2.4.1. A normal prototype
lookup precedes allocation and pattern and flags conversion. Retain
the temporary allocation even if validation fails. Conversions
which exit abruptly are outside this specialization. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpInstantiate
open Values (Text)
open RegExpConstructor (Ops protoKey convert Converted convert_iff raw)
open RegExpDispatch (Choice Mode)
open RegExpRecompile (Memory Runtime Reply finish Finished finished_iff Exit)
variable {α S : Type}

def instantiate (ops : Ops S) (rt : Runtime α S) (m : Memory α S) (p f : Value) :
    Option (Reply α S) := do
  let (.normal (.object base),u) ← get ops.getter m.heap ops.ctor protoKey
    (.object ops.ctor) ops.fuel | none
  let (i,h) := u.allocate (raw base)
  guard ((m.slots i).isNone)
  let (.normal s,t) ← convert ops h p | none
  let (.normal flags,v) ← convert ops t f | none
  finish rt {m with heap := v} i s flags

structure Instantiated (ops : Ops S) (rt : Runtime α S) (m : Memory α S) (p f : Value)
    (out : Reply α S) : Prop where
  created : ∃ base u i h s t flags v,
    Get ops.getter m.heap ops.ctor protoKey (.object ops.ctor) ops.fuel (.normal (.object base),u) ∧
    u.allocate (raw base) = (i,h) ∧ u.node i = none ∧ m.slots i = none ∧
    Converted ops h p (.normal s,t) ∧ Converted ops t f (.normal flags,v) ∧
    Finished rt {m with heap := v} i s flags out

theorem instantiated (ok : instantiate ops rt m p f = some out) :
    Instantiated ops rt m p f out := by
  unfold instantiate at ok
  obtain ⟨_,proto,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  next base u =>
    obtain ⟨_,guarded,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,first,ok⟩ := Assign.bind_some_iff.mp ok
    split at ok
    next s t =>
      obtain ⟨_,second,ok⟩ := Assign.bind_some_iff.mp ok
      split at ok
      next flags v =>
        have vacant : m.slots u.nodes.length = none := by
          cases h : m.slots u.nodes.length with
          | none => rfl
          | some => rw [h] at guarded;cases guarded
        exact ⟨base,u,_,_,s,t,flags,v,get_iff.mpr proto,rfl,
          u.allocate_fresh (raw base),vacant,convert_iff.mp first,convert_iff.mp second,finished_iff.mp ok⟩
      next => cases ok
    next => cases ok
  next => cases ok

end JsProof.Objects.RegExpInstantiate
