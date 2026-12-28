import Test262PrototypeBoundaryData

/-! The handler lookup is an ordinary data-property read. Missing
methods and calls to the supplied throwing function are distinct. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeBoundary
open Objects
open DescriptorScripts (Store State V root)
open Iteration.Indexed (read)
open Assignments (ascii)

def method (r : Identity) (h : Store) (handler : ObjectId) (k : Key) :
    Outcome State (Option ObjectId) :=
  match read h handler k with
  | some (.primitive .undef) => (.normal none,h)
  | some (.object fn) =>
    if fn == r.callback then (.normal (some fn),h)
    else (.typeError,poisoned h)
  | _ => (.typeError,poisoned h)

def callTrap (r : Identity) (h : Store) (f handler target : ObjectId) : Outcome State α :=
  if f == r.callback && handler == r.handler && target == r.target then raised h
  else (.typeError,poisoned h)

def hooks (r : Identity) : Proxies.Hooks State :=
  {Proxies.inert with
    link := r.link
    lookup := fun h id query => match query with
      | .setPrototype => method r h id (trapKey true)
      | .write => method r h id (.string (ascii "set"))
      | _ => (.typeError,poisoned h)
    setPrototype := fun h f handler target _ => callTrap r h f handler target}

def getLink (r : Identity) (h : Store) : Option (Outcome State V) :=
  (method r h r.handler (trapKey false)).bind fun f t =>
    match f with
    | none => Lineage.direct t r.target
    | some callback => some (callTrap r t callback r.handler r.target)

theorem lookup_data {h : Store} (r : Identity) (data : read h r.handler k = some (.object r.callback)) :
    Get PrototypeChange.invoke h r.handler k (.object r.handler) h.nodes.length
      (.normal (.object r.callback),h) ∧
    method r h r.handler k = (.normal (some r.callback),h) := by
  refine ⟨Iteration.Indexed.get_data data _,?_⟩
  simp only [method,data,show (r.callback == r.callback) = true from Nat.beq_refl _,ite_true]

theorem throw_trap (r : Identity) (h : Store) :
    callTrap (α := α) r h r.callback r.handler r.target = raised h := by
  simp only [callTrap,show (r.callback == r.callback) = true from Nat.beq_refl _,
    show (r.target == r.target) = true from Nat.beq_refl _,
    show (r.handler == r.handler) = true from Nat.beq_refl _,Bool.true_and,ite_true]

theorem get_trapped (r : Identity)
    (live : method r h r.handler (trapKey false) = (.normal (some r.callback),t)) :
    getLink r h = some (raised t) := by
  simp only [getLink,live,Outcome.bind,throw_trap]

theorem get_forward (r : Identity)
    (missing : method r h r.handler (trapKey false) = (.normal none,t)) :
    getLink r h = Lineage.direct t r.target := by
  simp only [getLink,missing,Outcome.bind]

theorem set_trapped (r : Identity) (p : Option ObjectId)
    (live : (hooks r).link h r.proxy = .live r.target r.handler)
    (base : (hooks r).link h r.target = .ordinary)
    (ready : (hooks r).lookup h r.handler .setPrototype = (.normal (some r.callback),t)) :
    Prototypes.internalSet (hooks r) h r.proxy p = some (raised t) := by
  rw [Prototypes.internalSet,Proxies.trapped_after_lookup live base ready]
  change Prototypes.finishTrap _ _ (callTrap r t r.callback r.handler r.target) = _
  rw [throw_trap];rfl

end JsProof.Test262.PrototypeBoundary
