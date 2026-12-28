import Test262IteratorObserverRealm

/-!
The Proxy get trap pushes a message first, then forwards with Reflect.get
using the original proxy as receiver. Successful trap results still pass
the post-trap invariant check. Other primitive conversions and unused
handler methods have no successful rule.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorObserver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take text datum)
open IteratorPlan (staticRead iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root stuck)
open Iteration.From (Handle)
open Assignment.Closing (Hooks returnKey)
open IteratorStream (completed complete_ok)
open IteratorShape (fromId)
open IteratorFrom (ObjectResult initial cfg returnFn func)

def returned (c : Context) (h : Memory) : Response :=
  match c.expected with
  | some i => (.normal (.object i),h)
  | none => IteratorTrace.allocate h (output c.setup.output)

/-- observeMethod applies the captured method to the original object,
not the proxy receiver of the observer. This closed path has zero arguments. -/
def baseCall (c : Context) (h : Memory) (fn : ObjectId) (self : V) (args : List V) :
    Option Response := do
  guard (decide (fn = c.original))
  guard (decide (self = .object c.target) || decide (self = .object c.proxy))
  guard args.isEmpty
  return returned c h

def invoke (c : Context) (h : Memory) (fn : ObjectId) (self : V) (args : List V) :
    Option Response := do
  guard (decide (self = .object c.proxy))
  if c.replacement = some fn then
    let label ← c.setup.callName
    let t ← event h c.log "call" label returnKey
    let .data n .. ← (ArrayCallback.argumentRecord root args).own Assign.lengthKey | none
    guard (decide (n = ArrayCallback.indexValue 0) && args.isEmpty)
    baseCall c t c.original (.object c.target) []
  else baseCall c h fn self args

def ops (c : Context) : Hooks Cell :=
  ⟨fun fn self args h => completed h (invoke c h fn self args),
    fun _ id => decide (id = c.original) || decide (c.replacement = some id)⟩

theorem called {c : Context} {h id label out}
    (installed : c.replacement = some id) (name : c.setup.callName = some label)
    (ok : invoke c h id (.object c.proxy) [] = some out) :
    ∃ t, event h c.log "call" label returnKey = some t ∧
      baseCall c t c.original (.object c.target) [] = some out := by
  have same : (guard (decide ((.object c.proxy : V) = .object c.proxy)) : Option Unit) = some () := by
    rw [decide_eq_true rfl];rfl
  unfold invoke at ok
  rw [same,ite_eq_left installed,name] at ok
  change (do let t ← event h c.log "call" label returnKey
             let .data n .. ← (ArrayCallback.argumentRecord root []).own Assign.lengthKey | none
             guard (decide (n = ArrayCallback.indexValue 0) && ([] : List V).isEmpty)
             baseCall c t c.original (.object c.target) []) = some out at ok
  obtain ⟨t,logged,rest⟩ := unpack ok
  rw [ArrayCallback.argument_length] at rest
  exact ⟨t,logged,rest⟩

def accepted : V → Bool
  | .primitive .undef | .object _ => true
  | _ => false

def reflect (c : Context) (h : Memory) (k : Key) (receiver : V) : Option Response := do
  let t ← event h c.log "get" c.setup.readName k
  let (.normal v,z) ← Objects.get (ops c).call t c.target k receiver t.nodes.length | none
  guard (accepted v)
  return (.normal v,z)

theorem reflected {c h k receiver v z}
    (ok : reflect c h k receiver = some (.normal v,z)) :
    ∃ t, event h c.log "get" c.setup.readName k = some t ∧
      Get (ops c).call t c.target k receiver t.nodes.length (.normal v,z) ∧
      accepted v = true := by
  obtain ⟨t,push,rest⟩ := unpack ok
  obtain ⟨⟨exit,tmp⟩,read,rest⟩ := unpack rest
  cases exit with
  | normal result =>
    obtain ⟨_,yes,eq⟩ := unpack rest
    cases eq
    exact ⟨t,push,get_iff.mpr read,guarded yes⟩
  | _ => cases rest

def proxy (c : Context) : Proxies.Hooks Cell :=
  {Proxies.inert with
   link := fun _ id => if id = c.proxy then .live c.target c.handler else .ordinary
   lookup := fun h receiver method =>
     if receiver = c.handler ∧ method = .read ∧ staticRead h receiver (key "get") = some (.object c.trap)
     then (.normal (some c.trap),h) else (.typeError,h)
   read := fun h fn receiver target k self =>
     if fn = c.trap ∧ receiver = c.handler ∧ target = c.target ∧ self = .object c.proxy then
       completed h (reflect c h k self) else stuck h}

theorem afterTrap {c : Context} {h k v z o}
    (distinct : c.target ≠ c.proxy)
    (handler : staticRead h c.handler (key "get") = some (.object c.trap))
    (run : reflect c h k (.object c.proxy) = some (.normal v,z))
    (node : z.node c.target = some o) :
    Proxies.get (proxy c) (ops c).call h c.proxy k (.object c.proxy) =
      Proxies.checked (Proxies.honorsRead v (o.own k)) z v := by
  apply Proxies.read_normal (handler := c.handler) (f := c.trap) (h' := h)
    (t := c.target) (o := o) _ _ _ _ node
  · exact (ite_eq_left rfl : (if c.proxy = c.proxy then Proxies.Link.live c.target c.handler
      else .ordinary) = _)
  · exact (ite_eq_right distinct : (if c.target = c.proxy then Proxies.Link.live c.target c.handler
      else .ordinary) = _)
  · exact ite_eq_left ⟨rfl,rfl,handler⟩
  · simp only [proxy,run,completed,true_and,ite_true]
end JsProof.Test262.IteratorObserver
