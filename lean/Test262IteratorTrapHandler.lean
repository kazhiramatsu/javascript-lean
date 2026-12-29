import Test262IteratorTrapRealm

/-! The proxy used as a handler defines only get. Its trap returns
a new function for each method selection, capturing the method key.
No assumption that lookup is free of effects is used. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorTrap
open Objects
open GeneratorMeta (V key guarded)
open IteratorTrace (Cell Memory Response stuck allocate data)
open IteratorPlan (staticRead static_get)
open IteratorInputs (hooks)

def bad (h : Memory) : Outcome Cell (Option ObjectId) := (.typeError,(stuck h).2)

def selectFactory (c : Observer) (h : Memory) (handler : ObjectId)
    (m : Proxies.Method) : Outcome Cell (Option ObjectId) :=
  if decide (handler = c.handler) && decide (m = .read) &&
    decide (staticRead h handler getKey = some (.object c.factory)) then
    (.normal (some c.factory),h)
  else bad h

theorem selected {c h i m fn t} (ok : selectFactory c h i m = (.normal (some fn),t)) :
    i = c.handler ∧ m = .read ∧ fn = c.factory ∧ t = h ∧
    Get hooks.call h i getKey (.object i) h.nodes.length (.normal (.object fn),h) := by
  unfold selectFactory at ok
  split at ok
  next yes =>
    obtain ⟨first,got⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨it,read⟩ := Bool.and_eq_true_iff.mp first
    cases ok
    exact ⟨of_decide_eq_true it,of_decide_eq_true read,rfl,rfl,
      static_get (of_decide_eq_true got) _⟩
  · cases ok

def factory (c : Observer) (h : Memory) (fn handler target : ObjectId)
    (_k : Key) (receiver : V) : Response :=
  if decide (fn = c.factory) && decide (handler = c.handler) &&
     decide (target = c.dummy) && decide (receiver = .object c.outer) then
    allocate h IteratorShape.ordinaryFunction
  else stuck h

theorem generated {c h fn handler target k receiver id t}
    (ok : factory c h fn handler target k receiver = (.normal (.object id),t)) :
    fn = c.factory ∧ handler = c.handler ∧ target = c.dummy ∧ receiver = .object c.outer ∧
    h.node id = none ∧ t.node id = some IteratorShape.ordinaryFunction := by
  unfold factory at ok
  split at ok
  next yes =>
    obtain ⟨abc,d⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨ab,last⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    cases ok
    exact ⟨of_decide_eq_true a,of_decide_eq_true b,of_decide_eq_true last,of_decide_eq_true d,
      h.allocate_fresh IteratorShape.ordinaryFunction,h.node_allocate _⟩
  · cases ok

def inner (c : Observer) : Proxies.Hooks Cell :=
  {Proxies.inert with link := link c, lookup := selectFactory c, read := factory c}

def capture (c : Observer) (h : Memory) (handler : ObjectId) (k : Key) :
    Option (ObjectId × Memory) := do
  guard (decide (handler = c.outer))
  let (.normal (.object fn),t) ← Proxies.get (inner c) hooks.call h handler k (.object handler)
    | none
  guard (decide (fn+1 = t.nodes.length))
  return (fn,t)

def Captured (c : Observer) (h : Memory) (handler : ObjectId) (k : Key)
    (fn : ObjectId) (t : Memory) :=
  handler = c.outer ∧ Proxies.get (inner c) hooks.call h handler k (.object handler) =
    some (.normal (.object fn),t) ∧ fn+1 = t.nodes.length

theorem captured {c h handler k fn t} (ok : capture c h handler k = some (fn,t)) :
    Captured c h handler k fn t := by
  obtain ⟨_,which,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨tag,u⟩,got,rest⟩ := Assign.bind_some_iff.mp rest
  cases tag with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨_,tested,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨of_decide_eq_true (guarded which),got,of_decide_eq_true (guarded tested)⟩
    | _ => cases rest
  | _ => cases rest

def lookup (c : Observer) (h : Memory) (handler : ObjectId)
    (m : Proxies.Method) : Outcome Cell (Option ObjectId) :=
  match capture c h handler (key (label m)) with
  | some (fn,t) => (.normal (some fn),t)
  | none => bad h

theorem looked_up {c h handler m fn t} (ok : lookup c h handler m = (.normal (some fn),t)) :
    Captured c h handler (key (label m)) fn t := by
  unfold lookup at ok
  split at ok
  next got => cases ok; exact captured got
  · cases ok

end JsProof.Test262.IteratorTrap
