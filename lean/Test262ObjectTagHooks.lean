import Test262ObjectTagBindings

/-!
Invoke an ordinary @@toStringTag getter with its actual receiver, or a
proxy trap with handler, target, property key and receiver. A revoker
removes the live link. Any later attempt to use that proxy sees the
revoked state, even if a prior Get completed normally.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
def objectCall (h : World) (mode : Boxing.Mode) (v : V) : Option (V × World) := do
  let r ← Boxing.run realm h mode v
  let .normal i := r.result | none
  return (.object i,r.heap)

def callback (h : World) (fn : ObjectId) :=
  (h.extra.callbacks.find? (fun p => p.1 == fn)).map Prod.snd

def closure (h : World) (action : Callback) : ObjectId × World :=
  let id := h.nodes.length
  let t := (allocate h (ObjectBox.functionObject 0) .action).2
  (id,{t with extra := {t.extra with callbacks := (id,action)::t.extra.callbacks}})

def revoke (h : World) (proxy : ObjectId) : World :=
  if h.extra.revoked.contains proxy then h
  else record {h with extra := {h.extra with revoked := proxy::h.extra.revoked}} (.revoke proxy)

def revokeHandle (h : World) (x : String) : Option World := do
  let .object handle ← lookup h x | none
  guard (h.extra.handles.contains handle)
  let o ← h.node handle
  let some (.data (.object fn) ..) := o.own (key "revoke") | none
  let some (.revoke target) := callback h fn | none
  return revoke (record h (.callback fn (.object handle) [])) target

def testError : Object :=
  ({prototype := some testPrototype} : Object).put (key "message") (.fresh (str ""))

def execute (h : World) (action : Callback) (args : List V) : ResultOf := do
  match action,args with
  | .getter .fail,[] =>
    return (.throwValue (.object h.nodes.length),(h.allocate testError).2)
  | .getter .blank,[] =>
    let (v,t) := allocate h ordinary
    return (.normal v,t)
  | .getter (.wrapped s),[] =>
    let (v,t) ← objectCall h .call (.primitive (.text s))
    return (.normal v,t)
  | .selfRevoke x,[.object _,.symbol 0,.object _] =>
    return (.normal .undef,← revokeHandle h x)
  | _,_ => none

def invoke (fn : ObjectId) (receiver : V) (args : List V) (h : World) : ResultOf := do
  let t := record h (.callback fn receiver args)
  if fn == iteratorGetter && args.isEmpty then return (.normal (str "Iterator"),t)
  execute t (← callback h fn) args

def invalid (h : World) : Outcome State α :=
  (.throwValue .undef,{h with extra := {h.extra with invalid := true}})

def call (fn : ObjectId) (receiver : V) (args : List V) (h : World) : Response :=
  (invoke fn receiver args h).getD (invalid h)

def trap (h : World) (handler : ObjectId) : Proxies.Method → Outcome State (Option ObjectId)
  | .read =>
    match Objects.get call h handler (key "get") (.object handler) h.nodes.length with
    | some (.normal (.primitive .undef),t) | some (.normal (.primitive .null),t) =>
      (.normal none,t)
    | some (.normal (.object fn),t) =>
      if callable t fn then (.normal (some fn),t) else (.typeError,t)
    | some (.normal _,t) | some (.typeError,t) => (.typeError,t)
    | some (.throwValue v,t) => (.throwValue v,t)
    | none => invalid h
  | _ => invalid h

def keyValue : Key → V
  | .string s => .primitive (.text s)
  | .symbol id => .symbol id

def hooks : Proxies.Hooks State where
  link := link
  lookup := trap
  keys := Proxies.inert.keys
  own := Proxies.inert.own
  complete := Proxies.inert.complete
  read := fun h fn handler target k receiver =>
    call fn (.object handler) [.object target,keyValue k,receiver] h
  write := Proxies.inert.write
  setPrototype := Proxies.inert.setPrototype

def ops : Tagging.Operations State where
  realm := realm
  brands := brands
  slots := fun h id => (shape h id).slots
  get := Tagging.dispatch hooks call

def newProxy (h : World) (target : ObjectId) (revocable : Bool) (during : Option String) :
    V × World :=
  let (handler,t) := match during with
    | none => (ordinary,h)
    | some x =>
      let (fn,t) := closure h (.selfRevoke x)
      (ordinary.put (key "get") (.fresh (.object fn)),t)
  let handlerId := t.nodes.length
  let r := (allocate t handler).2
  let proxy := r.nodes.length
  let u := (allocate r {} (.proxy (callable r target))).2
  let u := {u with extra := {u.extra with links := (proxy,target,handlerId)::u.extra.links}}
  if !revocable then (.object proxy,u)
  else
    let (fn,v) := closure u (.revoke proxy)
    let handle := (ordinary.put (key "proxy") (.fresh (.object proxy))).put
      (key "revoke") (.fresh (.object fn))
    let s := (allocate v handle).2
    (.object v.nodes.length,{s with extra := {s.extra with handles := v.nodes.length::s.extra.handles}})
end JsProof.Test262.ObjectTag
