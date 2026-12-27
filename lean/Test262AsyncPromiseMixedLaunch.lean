import Test262AsyncPromiseMixedSetup

/-!
The group is allocated only after the complete input list. Every cleanup reserves room for the restore, thenable-assimilation and forward jobs. Unused room has no effect on a drained queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open AsyncPromiseOrder (State Setup Group)
open PromiseMethod (World Segment)
open Async (bind_some)

def subscribe (s : State) (g : Group) : Option State := do
  let observer ← s.listen g.cap.dest (.client ⟨.absent,.absent⟩)
  observer.listen s.world.fresh.dest (.client ⟨.done,.done⟩)

def File.launch (f : File) : Option Snapshot := do
  let (values,rules,t) ← inputs f.initial [] f.values
  let group := t.makeGroup f.op values.length
  let (result,u) ← AsyncPromiseOrder.collect t f.op values
  guard (result.same (.promise group.cap.dest))
  let final ← subscribe u group
  return ⟨⟨group,rules,u.world.fresh⟩,final⟩

variable {s t : State} {g : Group} {f : File} {c : Context}

theorem subscribed (ok : subscribe s g = some t) :
    Setup s t ∧ ∃ middle, s.listen g.cap.dest (.client ⟨.absent,.absent⟩) = some middle ∧
      middle.listen s.world.fresh.dest (.client ⟨.done,.done⟩) = some t := by
  unfold subscribe at ok
  obtain ⟨middle,first,second⟩ := bind_some ok
  exact ⟨(Setup.listen first).trans (Setup.listen second),middle,first,second⟩

structure Started (f : File) (c : Context) (s : State) : Prop where
  effects : Setup f.initial s
  count : c.group.count = f.values.length
  op : c.group.op = f.op
  eager : ∃ values t u,
    inputs f.initial [] f.values = some (values,c.rules,t) ∧
    AsyncPromiseOrder.collect t f.op values = some (.promise c.group.cap.dest,u) ∧
    c.group = t.makeGroup f.op values.length ∧ c.watcher = u.world.fresh ∧
    subscribe u c.group = some s

theorem launch_ok (ok : f.launch = some ⟨c,s⟩) : Started f c s := by
  unfold File.launch at ok
  obtain ⟨⟨values,rules,t⟩,start,ok⟩ := bind_some ok
  obtain ⟨⟨result,u⟩,collect,ok⟩ := bind_some ok
  obtain ⟨identity,ok⟩ := AsyncPromiseIter.guardSome ok
  obtain ⟨_,watch,ok⟩ := bind_some ok
  cases ok
  obtain ⟨setup,count⟩ := inputs_setup start
  rw [(Async.Value.same_iff _ _).mp identity] at collect
  exact ⟨(setup.trans (Setup.collect collect)).trans (subscribed watch).1,count,rfl,
    values,t,u,start,collect,rfl,rfl,watch⟩

def extras : List (PromiseMethod.Pair × Rule) → Nat
  | [] => 0
  | (_,rule)::rest => (match rule.reaction with
    | .thenPair .. => 0
    | .cleanup _ => 3) + extras rest

def budget (c : Context) (s : State) := s.listeners.length + extras c.rules

end JsProof.Test262.AsyncPromiseMixed
