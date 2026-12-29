import ObjectProxyKeyList
import ObjectOwnDescriptorEffects
import Test262EnumerateOwnCollect

/-! A transparent list-producing trap and a descriptor trap returning
undefined. The receiver is a Proxy of a fresh extensible empty object.
Missing helper methods throw if selected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateTrapMissing
open Objects Values DescriptorScripts

def target : ObjectId := 2
def handler : ObjectId := 3
def proxy : ObjectId := 4
def ownFn : ObjectId := 5
def keysFn : ObjectId := 6

def ownKey := Key.string (Assignments.ascii "getOwnPropertyDescriptor")
def listKey := Key.string (Assignments.ascii "ownKeys")

def table := (normalObject.put ownKey (.fresh (.object ownFn))).put listKey (.fresh (.object keysFn))

def initial : Store :=
  ⟨[{},Arrays.build (some root) 0 [],normalObject,table,{},normalObject,normalObject],
    {arrays := [1], functions := [(ownFn,.empty),(keysFn,.opaqueFunction)]}⟩

def factory : Arrays.Factory State := {EnumerateOwn.factory with prototype := some 1}

def atKey (h : Store) (i : ObjectId) (k : Key) :=
  Objects.get invoke h i k (.object i) h.nodes.length

def method (h : Store) (i : ObjectId) (k : Key) : Outcome State (Option ObjectId) :=
  match atKey h i k with
  | some (.normal (.object f),t) => (.normal (some f),t)
  | _ => (.typeError,h)

def selected (h : Store) (i : ObjectId) : Proxies.Method → Outcome State (Option ObjectId)
  | .own => method h i ownKey
  | .keys => method h i listKey
  | _ => (.typeError,h)

def keyList (a : ObjectId) (h : Store) (fn self arg : ObjectId) : Outcome State (List Key) :=
  if fn == keysFn && self == handler && arg == target then
    (Proxies.KeyList.read (Proxies.KeyList.numeric invoke) 16 h a).getD (.typeError,h)
  else (.typeError,h)

def traps (a : ObjectId) : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun _ i => if i == proxy then .live target handler else .ordinary
    lookup := selected
    keys := keyList a
    own := fun h fn self arg _ =>
      if fn == ownFn && self == handler && arg == target then (.normal .missing,h)
      else (.typeError,h)}

def ops (a : ObjectId) : Objects.Enumerate.Ops State :=
  ⟨Proxies.methods (traps a) invoke,factory⟩

theorem typed_keys {a h fn self arg names t}
    (ok : keyList a h fn self arg = (.normal names,t)) :
    fn = keysFn ∧ self = handler ∧ arg = target ∧
    Proxies.KeyList.Obtained (Proxies.KeyList.numeric invoke) 16 h a names t := by
  unfold keyList at ok
  split at ok
  next yes =>
    obtain ⟨both,last⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
    refine ⟨of_decide_eq_true left,of_decide_eq_true right,of_decide_eq_true last,
      Proxies.KeyList.read_iff.mp ?_⟩
    cases read : Proxies.KeyList.read (Proxies.KeyList.numeric invoke) 16 h a with
    | none => rw [read] at ok; cases ok
    | some r => rw [read] at ok; exact congrArg some ok
  next => cases ok

theorem routes (a : ObjectId) :
    (traps a).lookup initial handler .keys = (.normal (some keysFn),initial) ∧
    (traps a).lookup initial handler .own = (.normal (some ownFn),initial) :=
  ⟨rfl,rfl⟩

end JsProof.Test262.EnumerateTrapMissing
