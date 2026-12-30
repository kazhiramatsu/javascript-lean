import ObjectIntlCanonicalEffect
import ObjectProxyHas

/-!
HasProperty on a live proxy may terminate before any element read.
The preceding length lookup observes the missing get trap and forwards
to the target with the proxy as receiver. The has trap then sees the
handler as this, the original target and the string key "0".
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical.Trap
open Values (Text)
open Effect (Log Memory ordinary log fail pair)
open Locales (text)
open Options (field)
open Assign (indexKey lengthKey)

def handler := ordinary.put (field "has") (.fresh (.object 6))
def initial (x y : Text) := Effect.realm ((pair (text x)).put (indexKey 1) (.fresh (text y))) handler
def link (_ : Memory) (id : ObjectId) : Proxies.Link :=
  if id = 5 then .live 3 4 else .ordinary

def lookup (h : Memory) (actor : ObjectId) : Proxies.Method → Outcome Log (Option ObjectId)
  | .read =>
    match get Effect.reject h actor Effect.getKey (.object actor) 2 with
    | some (.normal (.primitive .undef),t) => (.normal none,t)
    | some (.throwValue e,t) => (.throwValue e,t)
    | _ => (.typeError,h)
  | _ => (.typeError,h)

def method (h : Memory) (actor : ObjectId) :=
  Outcome.after (get Effect.reject h actor (field "has") (.object actor) 2) fun v t =>
    if v = .object 6 then some (.normal (some 6),t) else none

def trap (h : Memory) (id : ObjectId) (self : Value) (args : List Value) :
    Option (Outcome Log Value) := do
  guard (id = 6 ∧ self = .object 4)
  let [.object 3,k] := args | none
  let t := log h (.call id self args)
  return if k = text [48] then fail t else (.normal .undef,t)

def reads : Proxies.Hooks Log := {Proxies.inert with link:=link,lookup:=lookup}
def checks : Proxies.Presence.Hooks Log := ⟨link,method,trap⟩

def indexed : ArraySearch.Ops Log :=
  {Effect.indexed Effect.reject with
    get := fun h i k => do
      let e ← Effect.keyEvent k
      Proxies.get reads Effect.reject (log h e) i k (.object i)
    has := fun h i k => do
      let e ← Effect.presence k
      Proxies.Presence.run checks (log h e) i k }

def ops : Ops Log := {Effect.ops Effect.reject Effect.inert with indexed:=indexed}

def first (h : Memory) := log h .length
def attempted (h : Memory) := log (first h) (.has 0)
def args : List Value := [.object 3,text [48]]
def called (h : Memory) := log (attempted h) (.call 6 (.object 4) args)
def final (h : Memory) := ((called h).allocate {prototype:=some 8}).2

structure Raised (h : Memory) : Prop where
  noGet : Get Effect.reject (first h) 4 Effect.getKey (.object 4) 2 (.normal .undef,first h)
  forwarded : Get Effect.reject (first h) 3 lengthKey (.object 5) (first h).nodes.length
      (.normal (ArrayCallback.indexValue 2),first h)
  methodRead : Get Effect.reject (attempted h) 4 (field "has") (.object 4) 2
      (.normal (.object 6),attempted h)
  executed : Proxies.Presence.Executed checks (attempted h) 5 (indexKey 0) (.throwValue (.object 9),final h)
  fresh : (attempted h).node 9 = none
  marker : (final h).node 9 = some {prototype:=some 8}
  traversed : Traversed ops 5 h (.throwValue (.object 9),final h)
  result : ∀ self, run ops h self (.object 5) = some (.throwValue (.object 9),final h)
  order : (final h).extra = [.length,.has 0,.call 6 (.object 4) args]

theorem raised (x y : Text) : Raised (initial x y) := by
  let h := initial x y
  have len : ops.indexed.get h 5 lengthKey = some (.normal (ArrayCallback.indexValue 2),first h) := rfl
  have step : Proxies.Presence.run checks (attempted h) 5 (indexKey 0) =
      some (.throwValue (.object 9),final h) := rfl
  have path : Traversed ops 5 h (.throwValue (.object 9),final h) := by
    apply Effect.two len
    rw [Visited]
    exact .thrown (.thrown step)
  exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,Proxies.Presence.run_iff.mp step,rfl,rfl,path,
    Effect.thrown rfl path,rfl⟩

end JsProof.Objects.Intl.Canonical.Trap
