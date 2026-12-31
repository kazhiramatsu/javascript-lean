import Test262ArgumentLoopEditCount

/-! The initialization and direct-edit cases use the existing Entered and Steps judgments. Inner iterations share that same activation, including locals and the argument property map. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLoopEdit
open Objects
open Values (Datum Text)
open DescriptorScripts (Statement)
open ArgumentScripts (Frame Steps)

def repeatBody (strict : Bool) (c : Cycle) : Nat → Nat → Frame → Option Frame
  | 0,_,s => some s
  | n+1,i,s => do
    let t ← ArgumentScripts.execute strict false s (c.actions i)
    repeatBody strict c n (i+1) t

def run (strict : Bool) (b : Block) : Option Frame := do
  let s ← ArgumentScripts.invoke strict false (entry b)
  match b.body with
  | .direct .. => return s
  | .repeatAt c =>
    guard (small c.count && small c.trigger)
    repeatBody strict c c.count 0 s

inductive Iterated (strict : Bool) (c : Cycle) : Nat → Frame → Frame → Prop where
  | stop (done : CountedLoop.compare i c.count = false) : Iterated strict c i s s
  | more (active : CountedLoop.compare i c.count = true)
      (branch : c.actions i = if equal i c.trigger then
        [defineAt c.edit,.assign "ans" (nat c.next),expectAt c.readIndex (.name "ans")]
        else [expectAt c.readIndex (.name "ans")])
      (actions : Steps strict false s (c.actions i) u)
      (increment : CountedLoop.Increment i)
      (next : Iterated strict c (i+1) u t) : Iterated strict c i s t

theorem iterated {strict c count i s t}
    (ok : repeatBody strict c count i s = some t)
    (bound : c.count ≤ 2^53) (index : c.trigger ≤ 2^53)
    (total : i + count = c.count) : Iterated strict c i s t := by
  induction count generalizing i s with
  | zero =>
    cases ok
    change i = c.count at total
    rw [total]
    exact .stop (exact_stop bound)
  | succ count ih =>
    obtain ⟨u,body,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨lt,tail⟩ := interval total
    have small : i + 1 ≤ 2^53 := Nat.le_trans lt bound
    exact .more (exact_guard bound lt)
      (switched (Nat.le_trans (Nat.le_succ i) small) index)
      (ArgumentScripts.execute_iff.mp body) (CountedLoop.exact_increment small)
      (ih rest tail)

theorem Iterated.identity {strict c i s t} (ok : Iterated strict c i s t) : t.id = s.id := by
  induction ok with
  | stop => rfl
  | more _ _ actions _ _ ih => exact ih.trans actions.identity

end JsProof.Test262.ArgumentLoopEdit
