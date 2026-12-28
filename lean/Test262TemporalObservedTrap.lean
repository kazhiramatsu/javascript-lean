import ObjectTemporalObservedFailure
import ObjectProxyDispatch
import ObjectToPrimitive
import Test262TemporalOptionsObject

/-!
Projection of temporalHelpers.js propertyBagObserver to one access.
Slot 0 is the ordinary bag, slot 1 its Proxy, 2 the handler and 3 its
get trap. Slots 4 through 8 are private to a single conversion and
represent the wrapper, both accessors and both returned functions.
Only the original primitive and the appended log escape this scope.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalObserved
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

open TemporalOptions (fieldKey decode exact_key separate)

def table : Bag → Object
  | [] => {}
  | (f,x)::xs => (table xs).put (fieldKey f) (.fresh x.value)

variable {b : Bag} {k : Field} {v : Entry}

theorem own (found : fetch k b = some v) :
    (table b).own (fieldKey k) = some (.fresh v.value) := by
  induction b with
  | nil => cases found
  | cons pair xs ih =>
    obtain ⟨f,x⟩ := pair
    rw [fetch] at found
    by_cases same : k = f
    · rw [ite_eq_left same] at found
      cases found
      rw [table,same,Object.own_put]
    · rw [ite_eq_right same] at found
      rw [table,Object.own_put_other _ (separate same)]
      exact ih found

def wrap : Object :=
  { properties := [
      (Conversion.valueOfKey,.accessor (some 5) none true true),
      (Conversion.toStringKey,.accessor (some 6) none true true)] }

structure State where
  events : List Event
  current : Field
  captured : Objects.Value

abbrev Store := Heap State

def realm (b : Bag) (s : State) : Store :=
  { nodes := [table b,{},{},{},wrap,{},{},{},{}], extra := s }

def push (h : Store) (e : Event) : Store :=
  {h with extra := {h.extra with events := h.extra.events ++ [e]}}

def getter : Calls State := fun id receiver args h =>
  match id,receiver,args with
  | 5,.object 4,[] => (.normal (.object 7),push h (.getter h.extra.current .number))
  | 6,.object 4,[] => (.normal (.object 8),push h (.getter h.extra.current .text))
  | _,_,_ => (.typeError,h)

def result : Objects.Value → Objects.Value
  | .primitive .undef => .undef
  | _ => .object 4

def trap (h : Store) (key : Key) (receiver : Objects.Value) : Outcome State Objects.Value :=
  match decode key with
  | none => (.typeError,h)
  | some f =>
    let u := push h (.read f)
    match Objects.get getter u 0 key receiver u.nodes.length with
    | some (.normal x,s) => (.normal (result x),{s with extra := ⟨s.extra.events,f,x⟩})
    | _ => (.typeError,u)

def observer : Proxies.Hooks State :=
  { Proxies.inert with
    link := fun _ i => if i = 1 then .live 0 2 else .ordinary
    lookup := fun h id key =>
      match id,key with
      | 2,.read => (.normal (some 3),h)
      | _,_ => (.typeError,h)
    read := fun h id handler target key receiver =>
      match id,handler,target with
      | 3,2,0 => trap h key receiver
      | _,_,_ => (.typeError,h) }

def post (s : State) (k : Field) (v : Entry) : State := ⟨s.events ++ [.read k],k,v.value⟩

theorem forwards (s : State) (found : fetch k b = some v) (receiver : Objects.Value) :
    Objects.get getter (realm b s) 0 (fieldKey k) receiver 9 =
      some (.normal v.value,realm b s) := by
  have node : (realm b s).node 0 = some (table b) := rfl
  rw [Objects.get,search,node]
  dsimp only
  rw [own found]
  rfl

theorem traps (s : State) (found : fetch k b = some v) :
    trap (realm b s) (fieldKey k) (.object 1) =
      (.normal (result v.value),realm b (post s k v)) := by
  have get := forwards {s with events := s.events ++ [.read k]} found (.object 1)
  rw [trap,exact_key]
  dsimp only
  rw [show Objects.get getter (push (realm b s) (.read k)) 0 (fieldKey k) (.object 1)
      (push (realm b s) (.read k)).nodes.length = _ from get]
  rfl

theorem proxy_get (s : State) (found : fetch k b = some v) :
    Proxies.get observer getter (realm b s) 1 (fieldKey k) (.object 1) =
      some (.normal (result v.value),realm b (post s k v)) := by
  have body : observer.read (realm b s) 3 2 0 (fieldKey k) (.object 1) =
      (.normal (result v.value),realm b (post s k v)) := traps s found
  rw [Proxies.read_normal (f := 3) (handler := 2) (t := 0)
    (o := table b) rfl rfl rfl body rfl,own found]
  rfl

end JsProof.Test262.TemporalObserved
