import Test262AsyncPromiseMixedTransform

/-!
Evaluate eager initializers left to right. Nested all registers its own input listener. Wrapping an existing promise of the same constructor introduces no extra listener, allocation or queue entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open AsyncPromiseOrder (State Setup)
open PromiseMethod (World Segment Pair)
open Async (bind_some)

def source (s : State) : Seed → Option (Async.Value × State)
  | .immediate reject v =>
    AsyncPromiseOrder.leaf s (.head (.immediate reject (.literal v.value)))
  | .executor v =>
    AsyncPromiseOrder.leaf s (.head (.construct [.invoke true (.literal v.value)]))
  | .nested v => do
    let (p,t) ← AsyncPromiseOrder.leaf s (.head (.immediate true (.literal v.value)))
    AsyncPromiseOrder.collect t .all [p]

def register (s : State) (rules : Rules) (id : Nat) (seed : Seed) :
    Option Reaction → Option (Nat × Rules × State)
  | none => some (id,rules,s)
  | some link => do
    let cap := s.world.fresh
    let t ← s.listen id (.client ⟨.absent,.absent⟩)
    return (cap.dest,(cap,⟨seed,link⟩)::rules,t)

def wrap (s : State) (id : Nat) (again : Bool) : Option (Async.Value × State) := do
  if !again then return (.promise id,s)
  let (same,w) ← PromiseMethod.immediate s.world false (.promise id)
  return (.promise same,s.replace w)

theorem wrapped (s : State) (id : Nat) (again : Bool) :
    wrap s id again = some (.promise id,s) := by
  cases again <;> rfl

def evaluate (s : State) (rules : Rules) (x : Input) :
    Option (Async.Value × Rules × State) := do
  let (base,t) ← source s x.seed
  let .promise id := base | none
  let (result,table,u) ← register t rules id x.seed x.link
  let (v,w) ← wrap u result x.wrap
  return (v,table,w)

def inputs (s : State) (rules : Rules) : List Input → Option (List Async.Value × Rules × State)
  | [] => some ([],rules,s)
  | x::xs => do
    let (v,table,u) ← evaluate s rules x
    let (vs,rest,t) ← inputs u table xs
    return (v::vs,rest,t)

variable {s t : State} {r q : Rules} {v : Async.Value} {i id : Nat} {x : Input}

theorem source_setup {seed : Seed} (ok : source s seed = some (v,t)) : Setup s t := by
  cases seed with
  | nested =>
    rw [source] at ok
    obtain ⟨⟨_,_⟩,base,ok⟩ := bind_some ok
    exact (AsyncPromiseOrder.safe_leaf base).trans (Setup.collect ok)
  | _ => rw [source] at ok; exact AsyncPromiseOrder.safe_leaf ok

theorem registration {seed : Seed} {link : Option Reaction}
    (ok : register s r i seed link = some (id,q,t)) : Setup s t := by
  cases link with
  | none => cases ok; exact .refl _
  | some =>
    rw [register] at ok
    obtain ⟨_,step,ok⟩ := bind_some ok
    cases ok
    exact Setup.listen step

theorem evaluation (ok : evaluate s r x = some (v,q,t)) : Setup s t := by
  unfold evaluate at ok
  obtain ⟨⟨base,u⟩,start,ok⟩ := bind_some ok
  cases base with
  | promise =>
    obtain ⟨⟨id,table,w⟩,step,ok⟩ := bind_some ok
    obtain ⟨⟨_,_⟩,reuse,ok⟩ := bind_some ok
    rw [wrapped] at reuse
    cases reuse
    cases ok
    exact (source_setup start).trans (registration step)
  | _ => cases ok

theorem inputs_setup {xs : List Input} {vs : List Async.Value}
    (ok : inputs s r xs = some (vs,q,t)) : Setup s t ∧ vs.length = xs.length := by
  induction xs generalizing s r vs with
  | nil => cases ok; exact ⟨.refl _,rfl⟩
  | cons x xs ih =>
    rw [inputs] at ok
    obtain ⟨⟨_,_,_⟩,first,ok⟩ := bind_some ok
    obtain ⟨⟨_,_,_⟩,rest,ok⟩ := bind_some ok
    cases ok
    obtain ⟨move,len⟩ := ih rest
    exact ⟨(evaluation first).trans move,by rw [List.length_cons,List.length_cons,len]⟩

end JsProof.Test262.AsyncPromiseMixed
