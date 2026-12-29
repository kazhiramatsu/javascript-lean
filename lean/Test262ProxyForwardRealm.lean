import ObjectProxyInvokeLists
import Test262GeneratorMetaRealm

/-!
Shared Script projection for one or two live forwarding layers.
The handlers are ordinary object literals. Neither has accessors and
the intrinsic Object.prototype supplies none of the trap names.
Handler slot choices, including the spelling of the property, are
kept as data distinct from the method being invoked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyForward
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)

inductive Entry where
  | absent
  | undefined (name : String)
  | null (name : String)
  | trap (name : String)
  deriving Lean.ToExpr, Repr, DecidableEq

def objectProto := 0
def functionProto := 1
def arrayProto := 2
def callId := 3
def targetId := 4
def handlerId := 5
def innerId := 6
def trapId := 7
def outerOwner := 8
def outerId := 9
def contextId := 10
def otherId := 11
def resultId := 12

def plain : Object := { prototype := some objectProto }

def handler : Entry → Object
  | .absent => plain
  | .undefined x => plain.put (key x) (.fresh .undef)
  | .null x => plain.put (key x) (.fresh (.primitive .null))
  | .trap x => plain.put (key x) (.fresh (.object trapId))

def initial {S} (state : S) (target : Object) (first second : Entry)
    (context : Object := plain) (other : Object := fn functionProto "" 0)
    (result : Object := plain) (extra : List Object := []) : Heap S :=
  ⟨[{}, {prototype := some objectProto,properties := [hidden "call" (.object callId) true]},
    Arrays.build (some objectProto) 0 [], fn functionProto "call" 1,
    target, handler first, {}, fn functionProto "" 3,handler second,{},context,other,result] ++
    extra,state⟩

def links {S} : Forward.Links S := fun _ i =>
  if i = innerId then .live targetId handlerId else
  if i = outerId then .live innerId outerOwner else .ordinary

def inert {S} : Calls S := fun _ _ _ h => (.typeError,h)

def eligibleTrap {S} : Forward.Enabled S := fun _ f => decide (f = trapId)

def lookup {S} (name : String) : Forward.Lookup S :=
  Forward.ordinaryLookup inert eligibleTrap (key name)

def ordinaryRead {S} (k : Key) (self : V) (read : Calls S := inert) :
    Proxies.Direct S V := fun h i => Objects.get read h i k self h.nodes.length

/-- No active get trap is represented on this path. A selected trap
requires the full validation path and gives no proof here. -/
def readThrough {S} (k : Key) (self : V) (read : Calls S := inert) :
    Proxies.Direct S V :=
  Forward.through links (lookup "get") (ordinaryRead k self read)
    (fun _ _ _ _ => none) 3

def getThrough {S} (h : Heap S) (i : ObjectId) (k : Key) : Option V := do
  let (.normal v,_) ← readThrough k (.object i) inert h i | none
  return v

def invokes {S} (call : BoundForward.Call S) (build : BoundForward.Build S)
    (trap : BoundForward.Call S) : Forward.Machine S :=
  ⟨links,lookup "apply",lookup "construct",call,build,trap,arrayProto⟩

theorem inner {S} (h : Heap S) : links h innerId = .live targetId handlerId := rfl
theorem outer {S} (h : Heap S) : links h outerId = .live innerId outerOwner := rfl
theorem noTraps {S} (h : Heap S) : links h targetId = .ordinary := rfl

variable {S : Type} {h t u : Heap S} {k : String}
  {base : Proxies.Direct S A} {trap : Proxies.Trapped S A}

theorem two_missing (a : lookup k h outerOwner = some (.normal none,t))
    (b : lookup k t handlerId = some (.normal none,u)) :
    Forward.through links (lookup k) base trap 3 h outerId = base u targetId := by
  rw [Forward.only_target (outer _) a,Forward.only_target (inner _) b,
    Forward.only_ordinary (noTraps _)]

theorem one_trap (a : lookup k h outerOwner = some (.normal none,t))
    (b : lookup k t handlerId = some (.normal (some trapId),u)) :
    Forward.through links (lookup k) base trap 3 h outerId = trap u trapId handlerId targetId := by
  rw [Forward.only_target (outer _) a,Forward.only_trap (inner _) b]

end JsProof.Test262.ProxyForward
