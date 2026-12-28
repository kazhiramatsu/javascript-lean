import Test262ResourceTurnOrder

/-! Fully delimited asyncTest bodies. There are no host calls
inside these closures. Only a successful final resumption can reach
the return from the outer async function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.ResourceTurn
open Objects ResourceQueue
open GeneratorMeta (V key ascii num flag str)

def resume (s : State) (result : Nat) : Option State := do
  let caller ← subscribe s result .observe
  let t ← run 4 caller
  guard (t.finished = some ResourcePromise.success ∧ t.jobs.queue.isEmpty ∧ t.jobs.unhandled.isEmpty)
  return {t with finished := none}

theorem resumed {s i u} (ok : resume s i = some u) :
    ∃ caller t, subscribe s i .observe = some caller ∧ Drained caller t ∧
      t.finished = some ResourcePromise.success ∧ t.jobs.queue = [] ∧ t.jobs.unhandled = [] ∧
      u = {t with finished := none} := by
  obtain ⟨caller,job,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,out,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,condition,last⟩ := Assign.bind_some_iff.mp rest
  have ⟨value,empty,handled⟩ := ResourceStack.gate.mp condition
  cases last
  exact ⟨caller,t,job,drained out,value,List.isEmpty_iff.mp empty,List.isEmpty_iff.mp handled,rfl⟩

def single (mode : Use) : Option State := do
  let (i,s) ← setup mode
  let (id,t) ← start i s
  resume t id

theorem awaited (m : Use) :
    ∃ s, single m = some s ∧ s.jobs.queue = [] ∧ s.jobs.unhandled = [] ∧
      s.executed = (if m.wait then [.complete 0,.observe] else [.observe]) := by
  cases m <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

def marker : Option (V × V × V) := do
  let (i,s) ← setup .absent
  let a ← ResourceStack.load .async s.world i "disposed"
  let (id,t) ← start i s
  let b ← ResourceStack.load .async t.world i "disposed"
  let u ← resume t id
  let c ← ResourceStack.load .async u.world i "disposed"
  return (a,b,c)

theorem before_suspend : marker = some (flag false,flag true,flag true) := rfl

def repeatClose : Option State := do
  let (i,s) ← setup .absent
  let (p,s) ← start i s
  let (q,s) ← start i s
  let s ← resume s q
  let s ← resume s p
  let (r,s) ← start i s
  resume s r

theorem repeated :
    ∃ s, repeatClose = some s ∧ s.jobs.fresh = 3 ∧ s.jobs.queue = [] ∧
      s.jobs.unhandled = [] ∧ s.executed = [.observe,.observe,.observe] :=
  ⟨_,rfl,rfl,rfl,rfl,rfl⟩

def check : Program → Bool
  | .alone m => (single m).isSome
  | .marker a b c => decide (marker = some (flag a,flag b,flag c))
  | .repeatClose => repeatClose.isSome
  | .order m a b c labels => ordered m a b c labels

def Verified : Program → Prop
  | .alone m => ∃ s, single m = some s ∧ s.jobs.queue = [] ∧ s.jobs.unhandled = [] ∧
      s.executed = (if m.wait then [.complete 0,.observe] else [.observe])
  | .marker a b c => marker = some (flag a,flag b,flag c)
  | .repeatClose => ∃ s, repeatClose = some s ∧ s.jobs.fresh = 3 ∧ s.jobs.queue = [] ∧
      s.jobs.unhandled = [] ∧ s.executed = [.observe,.observe,.observe]
  | .order m a b c labels => Ordered m a b c labels

theorem verified {p} (ok : check p = true) : Verified p := by
  cases p with
  | alone m => exact awaited m
  | marker a b c =>
    change marker = some (flag a,flag b,flag c)
    exact of_decide_eq_true ok
  | repeatClose => exact repeated
  | order => exact checked_order ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.ResourceTurn
