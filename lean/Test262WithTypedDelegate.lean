import Test262WithTypedIndex
import Test262WithEvalReference

/-!
ES2025 §§9.1.1.2.5, 10.1.9.2, 10.4.5.3 and 10.4.5.6. Recheck the selected binding object after RHS effects. For a distinct Receiver and an invalid index, delegation succeeds without creating a property or converting the assigned value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithTyped
open Objects
open Objects.TypedArrays (Witness)
open Values (Text)
open GeneratorMeta (unpack repack)

variable {S : Type}

/-- The ordinary holder has no own descriptor. Delegate HasProperty
    to its typed array parent for a recognized numeric key. -/
def still (w : Witness) (name : Text) (receiver : ObjectId) (h : Heap S) : Option Bool := do
  let holder ← h.node receiver
  guard (holder.own (.string name) = none)
  guard (holder.prototype = some w.id)
  pure (valid w (← canonical name))

/-- Keep Receiver unchanged while delegating Set. The same-receiver and
    valid-index paths require other algorithms and are unsupported here. -/
def delegate (w : Witness) (name : Text) (receiver : ObjectId) (_value : Objects.Value)
    (h : Heap S) : Option (Outcome S Bool) := do
  guard (receiver ≠ w.id)
  let .false ← still w name receiver h | none
  pure (.normal true,h)

def write (c : Compound.Env.Context S) (w : Witness) (receiver : ObjectId)
    (v : Objects.Value) (h : Heap S) : Option (Outcome S Unit) := do
  let present ← still w c.name receiver h
  if !present && c.strict then return ← Compound.Env.missing c h
  let (.normal true,t) ← delegate w c.name receiver v h | none
  pure (.normal (),t)

def Absent (w : Witness) (name : Text) (receiver : ObjectId) (h : Heap S) : Prop :=
  ∃ o n, h.node receiver = some o ∧ o.own (.string name) = none ∧
    o.prototype = some w.id ∧ canonical name = some n ∧ ¬InBounds w n

variable {w : Witness} {name : Text} {i : ObjectId} {h : Heap S}
  {c : Compound.Env.Context S}

theorem still_iff : still w name i h = some false ↔ Absent w name i h := by
  constructor
  · intro ok
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨_,gone,ok⟩ := unpack ok
    obtain ⟨_,link,ok⟩ := unpack ok
    obtain ⟨n,key,ok⟩ := unpack ok
    have invalid : valid w n = false := Option.some.inj ok
    exact ⟨o,n,node,ScopeEval.allowed gone,ScopeEval.allowed link,key,
      fun hit => Bool.false_ne_true (invalid.symm.trans (valid_iff.mpr hit))⟩
  · rintro ⟨o,n,node,gone,link,key,bad⟩
    have invalid : valid w n = false := Bool.eq_false_iff.mpr (fun ok => bad (valid_iff.mp ok))
    refine repack node (repack (x := ()) ?_ (repack (x := ()) ?_ (repack key ?_)))
    · rw [guard,ite_eq_left gone];rfl
    · rw [guard,ite_eq_left link];rfl
    · exact congrArg some invalid

theorem true_unchanged (v : Objects.Value) :
    delegate w name i v h = some (.normal true,h) ↔ i ≠ w.id ∧ Absent w name i h := by
  constructor
  · intro ok
    obtain ⟨_,other,ok⟩ := unpack ok
    obtain ⟨b,present,ok⟩ := unpack ok
    cases b
    · exact ⟨ScopeEval.allowed other,still_iff.mp present⟩
    · cases ok
  · rintro ⟨other,gone⟩
    exact repack (x := ()) (by rw [guard,ite_eq_left other];rfl)
      (repack (still_iff.mpr gone) rfl)

theorem strict_gone (strict : c.strict = true) (gone : Absent w c.name i h) (v) :
    write c w i v h = Compound.Env.missing c h := by
  rw [write,still_iff.mpr gone,strict]
  cases hit : Compound.Env.missing (A := Unit) c h <;> rfl

theorem sloppy_gone (sloppy : c.strict = false) (other : i ≠ w.id)
    (gone : Absent w c.name i h) (v) :
    write c w i v h = some (.normal (),h) := by
  refine repack (still_iff.mpr gone) ?_
  rw [sloppy]
  exact repack ((true_unchanged v).mpr ⟨other,gone⟩) rfl

end JsProof.Test262.WithTyped
