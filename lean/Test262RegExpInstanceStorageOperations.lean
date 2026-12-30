import Test262RegExpInstanceStorageObject

/-! Preserve the matcher's internal state across invocations and
same-object descriptor redefinitions. Read-only failure is accepted
only for a caught TypeError that leaves the receiver unchanged. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

namespace JsProof.Test262.RegExpInstanceStorage
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open RegExpExec (lastKey)

def exec (f : Frame) (subject : Text) (caught : Bool) : Option Frame := do
  let a ← f.current
  let (c,t) ← RegExpContext.invoke a.code.rule a.id .exec (.text subject) f.heap
  match caught,c with
  | false,.normal _ => return {f with heap := t}
  | true,.typeError =>
    guard (f.heap.node a.id = t.node a.id)
    return {f with heap := t}
  | _,_ => none

def Executed (f : Frame) (subject : Text) (caught : Bool) (g : Frame) :=
  ∃ a, f.current = some a ∧ g.current = f.current ∧ g.saved = f.saved ∧
    if caught then
      RegExpContext.Invoked a.code.rule a.id .exec (.text subject) f.heap (.typeError,g.heap) ∧
        f.heap.node a.id = g.heap.node a.id
    else ∃ result, RegExpContext.Invoked a.code.rule a.id .exec (.text subject)
      f.heap (.normal result,g.heap)

theorem executed (ok : exec f subject caught = some g) : Executed f subject caught g := by
  obtain ⟨a,ref,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,t⟩,yes,done⟩ := Assign.bind_some_iff.mp rest
  cases caught <;> cases c
  · cases done; exact ⟨a,ref,rfl,rfl,_,RegExpContext.invoked yes⟩
  · cases done
  · cases done
  · cases done
  · obtain ⟨_,same,final⟩ := Assign.bind_some_iff.mp done
    cases final
    refine ⟨a,ref,rfl,rfl,RegExpContext.invoked yes,?_⟩
    by_cases eq : f.heap.node a.id = t.node a.id
    · exact eq
    · simp only [guard,eq,↓reduceIte] at same; cases same
  · cases done

def probe (f : Frame) (arg : Operand) : Option Frame := do
  let a ← f.current
  let v ← arg.resolve f
  let o ← f.heap.node a.id
  if o.own lastKey = some (data v) then some f else none

def Probed (f : Frame) (arg : Operand) :=
  ∃ a v, f.current = some a ∧ arg.resolve f = some v ∧ Inspected f.heap a.id lastKey v

theorem probed (ok : probe f arg = some g) : Probed f arg ∧ g = f := by
  obtain ⟨a,ref,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,called,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next yes => exact ⟨⟨a,v,ref,called,inspect node yes⟩,(Option.some.inj done).symm⟩
  next => cases done

def flag (f : Frame) (b : Bool) : Option Frame := do
  let a ← f.current
  let o ← f.heap.node a.id
  let some (.data _ w _ _) := o.own lastKey | none
  if w = b then some f else none

def Saw (f : Frame) (b : Bool) :=
  ∃ a d t v e c, f.current = some a ∧
    IntrinsicOwn.getOwnDescriptor f.heap a.id 0 lastKey = some (.normal (.object d),t) ∧
    IntrinsicOwn.Fresh f.heap t 0 d (.data v b e c) ∧
    IntrinsicOwn.Reads t d IntrinsicOwn.Part.writable.key (.primitive (.flag b))

theorem observed (ok : flag f b = some g) : Saw f b ∧ g = f := by
  obtain ⟨a,ref,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp rest
  cases own : o.own lastKey with
  | none => rw [own] at done; cases done
  | some d =>
    rw [own] at done
    cases d with
    | accessor => cases done
    | data v w e c =>
      change (if w = b then some f else none) = _ at done
      split at done
      next eq =>
        subst w
        obtain ⟨j,t,get,fresh⟩ := IntrinsicOwn.returned node own 0
        exact ⟨⟨a,j,t,v,e,c,ref,get,fresh,fresh.read rfl⟩,(Option.some.inj done).symm⟩
      next => cases done

end JsProof.Test262.RegExpInstanceStorage
