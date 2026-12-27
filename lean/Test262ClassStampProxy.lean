import Test262ClassStampSyntax
import ObjectProxyDispatch
import ObjectRules

/-!
Private slots belong to the object that actually receives them. A proxy
around an initialized target has none of that target's private elements.
Conversely, a proxy returned by super can itself receive a private layer.
The admitted trap appends one string key and reads target[key]. The log
is a dense list of keys whose identity and other properties never escape.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Stamp
open Values Objects

structure Route where
  target : ObjectId
  handler : ObjectId
  deriving Repr

abbrev Routes := List (ObjectId × Route)
abbrev History := List Text
abbrev View := Heap History

structure World where
  heap : Store
  routes : Routes := []
  log : History := []
  saved : List (String × Datum) := []
  deriving Repr

def World.view (w : World) : View := ⟨w.heap.nodes,w.log⟩

def World.update (w : World) (v : View) : World :=
  {w with heap := {w.heap with nodes := v.nodes},log := v.extra}

def World.init (s : Setup) : World :=
  {heap := {extra := {cell := s.start}}}

abbrev Answer (α : Type) := Objects.Completion α × World

def noCalls : Calls α := fun _ _ _ h => (.throwValue .undef,h)

def link (rs : Routes) (oid : ObjectId) : Proxies.Link :=
  match lookup oid rs with
  | some r => .live r.target r.handler
  | none => .ordinary

def getKey := Key.string (bytes "get" |>.map Char.toNat)

def trapLookup (h : View) (handler : ObjectId) (which : Proxies.Method) :
    Outcome History (Option ObjectId) :=
  match which with
  | .read =>
    match Objects.get noCalls h handler getKey (.object handler) h.nodes.length with
    | some (.normal (.object fid),next) => (.normal (some fid),next)
    | some (.normal (.primitive .undef),next) => (.normal none,next)
    | _ => (.throwValue .undef,h)
  | _ => (.throwValue .undef,h)

def trapRead (h : View) (_fid _handler target : ObjectId) (key : Key) (_self : Objects.Value) :
    Outcome History Objects.Value :=
  match key with
  | .string units =>
    let next := {h with extra := h.extra ++ [units]}
    (Objects.get noCalls next target key (.object target) next.nodes.length).getD
      (.throwValue .undef,next)
  | .symbol _ => (.throwValue .undef,h)

def hooks (rs : Routes) : Proxies.Hooks History :=
  {Proxies.inert with link := fun _ => link rs, lookup := trapLookup, read := trapRead}

def createProxy (w : World) (target : ObjectId) (logging : Bool) : ObjectId × World :=
  let (handler,after) :=
    if logging then
      let (fid,h) := w.heap.allocate {}
      h.allocate {properties := [(getKey,.fresh (.object fid))]}
    else w.heap.allocate {}
  let (proxy,next) := after.allocate {}
  (proxy,{w with heap := next,routes := (proxy,⟨target,handler⟩) :: w.routes})

def select (w : World) (receiver : ObjectId) (method : String) : Option (ObjectId × World) := do
  let key ← nameKey method
  let (.normal (.object fid),view) ←
    Proxies.get (hooks w.routes) noCalls w.view receiver key (.object receiver) | none
  return (fid,w.update view)

def executeMethod (w : World) (receiver : ObjectId) (method : String) :
    Option (Answer Datum) := do
  let (fid,selected) ← select w receiver method
  let (status,h) ← applyCode 2 fid receiver .undef selected.heap
  return (status,{selected with heap := h})

def Call.invoke (q : Call) (w : World) : Option (Answer Datum) := do
  let target ← bound w.heap q.target
  executeMethod w target q.method

def Selected (w : World) (receiver : ObjectId) (method : String) (fid : ObjectId)
    (after : World) : Prop :=
  ∃ key view, nameKey method = some key ∧
    Proxies.get (hooks w.routes) noCalls w.view receiver key (.object receiver) =
      some (.normal (.object fid),view) ∧ after = w.update view

theorem selected {w receiver method fid after}
    (ok : select w receiver method = some (fid,after)) :
    Selected w receiver method fid after := by
  rw [select] at ok
  obtain ⟨key,named,ok⟩ := splitBind ok
  obtain ⟨⟨out,v⟩,found,ok⟩ := splitBind ok
  cases out with
  | normal value =>
    cases value with
    | object id => cases ok; exact ⟨key,v,named,found,rfl⟩
    | _ => cases ok
  | _ => cases ok

theorem receiver_unchanged {w source method status final}
    (ok : executeMethod w source method = some (status,final)) :
    ∃ fid after heap, Selected w source method fid after ∧
      applyCode 2 fid source .undef after.heap = some (status,heap) ∧
      final = {after with heap} := by
  rw [executeMethod] at ok
  obtain ⟨⟨fid,after⟩,lookupDone,ok⟩ := splitBind ok
  obtain ⟨⟨result,h⟩,called,ok⟩ := splitBind ok
  cases ok
  exact ⟨fid,after,h,selected lookupDone,called,rfl⟩

theorem private_lookup_unchanged (w : World) (target : ObjectId) (logging : Bool) (a : Address) :
    findSlot (createProxy w target logging).2.heap a = findSlot w.heap a := by
  cases logging <;> rfl

theorem private_only (w : World) (a : Address) (slot : Slot) :
    ({w with heap := putSlot w.heap a slot} : World).view = w.view := rfl

theorem direct_get {w : World} {proxy route k}
    (proxyEntry : lookup proxy w.routes = some route)
    (ordinary : lookup route.target w.routes = none)
    (absent : trapLookup w.view route.handler .read = (.normal none,w.view)) :
    Proxies.get (hooks w.routes) noCalls w.view proxy k (.object proxy) =
      Objects.get noCalls w.view route.target k (.object proxy) w.view.nodes.length := by
  have p : (hooks w.routes).link w.view proxy = .live route.target route.handler := by
    change link w.routes proxy = _
    rw [link,proxyEntry]
  have t : (hooks w.routes).link w.view route.target = .ordinary := by
    change link w.routes route.target = _
    rw [link,ordinary]
  unfold Proxies.get
  exact Proxies.forwarded p t absent

theorem recorded {h : View} {fid handler target name self result}
    (found : Get noCalls {h with extra := h.extra ++ [name]} target (.string name)
      (.object target) h.nodes.length result) :
    trapRead h fid handler target (.string name) self = result := by
  change (Objects.get noCalls {h with extra := h.extra ++ [name]} target (.string name)
    (.object target) h.nodes.length).getD _ = result
  rw [get_iff.mp found]
  rfl
end JsProof.Test262.Classes.Stamp
