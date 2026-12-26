import ObjectProxyDispatch
import ObjectEffects

/-! Reflect.set and the receiver side of OrdinarySetWithOwnDescriptor.
An ordinary target may have a proxy as the receiver, including the proxy
whose set trap was absent. The default defineProperty path is supported.
A custom defineProperty trap is deliberately unsupported. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Proxies
variable {S : Type}

inductive Definition where
  | valueOnly | fresh

-- A proxy's GetOwnProperty may differ from the target's actual descriptor.
-- Revalidate the partial or complete update against the current target.
def replacement (mode : Definition) (o : Object) (key : Key) (v : Value) : Option Descriptor :=
  match mode, o.own key with
  | .fresh, none => if o.extensible then some (.fresh v) else none
  | .fresh, some d => if d.configurable then some (.fresh v) else none
  | .valueOnly, none => if o.extensible then some (.data v false false false) else none
  | .valueOnly, some (.accessor _ _ e c) => if c then some (.data v false e c) else none
  | .valueOnly, some (.data old w e c) =>
    if c || w || decide (v = old) then some (.data v w e c) else none

def ordinaryDefine (mode : Definition) (k : Key) (v : Value) : Direct S Bool := fun h i => do
  let o ← h.node i
  match replacement mode o k v with
  | none => return (.normal false,h)
  | some d => return (.normal true,h.setNode i (o.put k d))

def define (hooks : Hooks S) (mode : Definition) (k : Key) (v : Value) : Direct S Bool :=
  dispatch hooks .define (ordinaryDefine mode k v) (fun _ _ _ _ => none)

def afterReceiver (hooks : Hooks S) (i : ObjectId) (k : Key) (v : Value)
    (found : Option Descriptor) (h : Heap S) : Option (Outcome S Bool) :=
  match found with
  | some (.accessor ..) | some (.data _ false ..) => some (.normal false,h)
  | some (.data _ true ..) => define hooks .valueOnly k v h i
  | none => define hooks .fresh k v h i

def proxyData (hooks : Hooks S) (h : Heap S) (i : ObjectId) (k : Key) (v : Value) :
    Option (Outcome S Bool) :=
  (own hooks h i k).bind fun result => result.bind (afterReceiver hooks i k v)

-- A setter receives the original proxy as this. Only the writable data
-- branch asks the receiver for its own property descriptor.
def withProxyReceiver (hooks : Hooks S) (call : Calls S) (h : Heap S)
    (base : ObjectId) (k : Key) (v : Value) (receiver : ObjectId) :
    Option (Outcome S Bool) := do
  let hit ← search h base k h.nodes.length
  let found := hit.map Found.descriptor
  match found with
  | none | some (.data _ true ..) => proxyData hooks h receiver k v
  | _ => writeDescriptor call h k v (.object receiver) found

def toOrdinary (hooks : Hooks S) (call : Calls S) (k : Key) (v receiver : Value) :
    Direct S Bool := fun h base =>
  match receiver with
  | .object id =>
    match hooks.link h id with
    | .ordinary => Objects.set call h base k v receiver h.nodes.length
    | _ => withProxyReceiver hooks call h base k v id
  | _ => Objects.set call h base k v receiver h.nodes.length

-- A false trap result bypasses the invariant check. A true result inspects
-- the post-trap target and cannot falsify a frozen data or setterless
-- accessor invariant. Internal-method failure preserves all trap effects.
def finishWrite (target : ObjectId) (key : Key) (value : Value) (out : Outcome S Bool) :
    Option (Outcome S Bool) :=
  out.bind fun success after =>
    if success then do
      let o ← after.node target
      checked (honorsWrite value (o.own key)) after true
    else some (.normal false,after)

def set (hooks : Hooks S) (call : Calls S) (h : Heap S) (base : ObjectId) (k : Key)
    (value receiver : Value) : Option (Outcome S Bool) :=
  dispatch hooks .write (toOrdinary hooks call k value receiver)
    (fun state f handler target =>
      finishWrite target k value (hooks.write state f handler target k value receiver))
    h base

-- The key has already been converted to a property key. Explicit
-- undefined is a primitive receiver, distinct from the omitted receiver.
def reflectSet (hooks : Hooks S) (call : Calls S) (h : Heap S) (target : Value) (key : Key)
    (value : Value) (receiver : Option Value := none) : Option (Outcome S Bool) :=
  match target with
  | .object i => set hooks call h i key value (receiver.getD target)
  | _ => some (.typeError,h)

variable {hooks : Hooks S} {h h' after : Heap S} {i t handler f : ObjectId}
  {key : Key} {value receiver err : Value} {call : Calls S}

theorem default_receiver (hooks : Hooks S) (call : Calls S) (h : Heap S)
    (i : ObjectId) (key : Key) (v : Value) :
    reflectSet hooks call h (.object i) key v = set hooks call h i key v (.object i) := rfl

theorem explicit_receiver (hooks : Hooks S) (call : Calls S) (h : Heap S)
    (i : ObjectId) (key : Key) (v r : Value) :
    reflectSet hooks call h (.object i) key v (some r) = set hooks call h i key v r := rfl

theorem ordinary_set {id : ObjectId} (base : hooks.link h t = .ordinary)
    (recv : hooks.link h id = .ordinary) (call : Calls S) (key : Key) (v : Value) :
    set hooks call h t key v (.object id) =
      Objects.set call h t key v (.object id) h.nodes.length := by
  simp only [set,dispatch,base,toOrdinary,recv]

theorem write_refused (proxy : hooks.link h i = .live t handler) (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler .write = (.normal (some f),h'))
    (refused : hooks.write h' f handler t key value receiver = (.normal false,after))
    (call : Calls S) :
    set hooks call h i key value receiver = some (.normal false,after) := by
  rw [set,trapped_after_lookup proxy base chosen,refused]
  rfl

theorem write_thrown (proxy : hooks.link h i = .live t handler) (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler .write = (.normal (some f),h'))
    (raised : hooks.write h' f handler t key value receiver = (.throwValue err,after))
    (call : Calls S) :
    set hooks call h i key value receiver = some (.throwValue err,after) := by
  rw [set,trapped_after_lookup proxy base chosen,raised]
  rfl

theorem write_success {o : Object} (proxy : hooks.link h i = .live t handler)
    (base : hooks.link h t = .ordinary)
    (chosen : hooks.lookup h handler .write = (.normal (some f),h'))
    (reported : hooks.write h' f handler t key value receiver = (.normal true,after))
    (node : after.node t = some o) (call : Calls S) :
    set hooks call h i key value receiver = checked (honorsWrite value (o.own key)) after true := by
  rw [set,trapped_after_lookup proxy base chosen,reported]
  simp only [finishWrite,Outcome.bind,ite_true,node]
  rfl

theorem forwarded_setter {owner setter : ObjectId} {getter : Option ObjectId} {e c : Bool}
    (proxy : hooks.link h i = .live t handler) (base : hooks.link h t = .ordinary)
    (absent : hooks.lookup h handler .write = (.normal none,h'))
    (found : search h' t key h'.nodes.length =
      some (some ⟨owner,.accessor getter (some setter) e c⟩)) (call : Calls S) (v : Value) :
    reflectSet hooks call h (.object i) key v =
      some (Outcome.map (fun _ => true) (call setter (.object i) [v] h')) := by
  rw [default_receiver,set,forwarded proxy base absent]
  unfold toOrdinary
  cases link : hooks.link h' i with
  | ordinary => simp only [link,Objects.set,found]; rfl
  | _ => simp only [link,withProxyReceiver,found]; rfl

end JsProof.Objects.Proxies
