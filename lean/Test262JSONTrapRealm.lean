import Test262JSONGetter
import ObjectProxyChain
import ObjectProxyDelete
import ObjectIntegrityProxy
import ObjectArrayWrite

/-! Captured data, target, handler and proxy identities occupy
disjoint slots in the realm before JSON construction. The hidden
function bodies are selected by their identities. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONTrap
open Objects
open Values (Text)
open GeneratorMeta (V Store key)

inductive Target where
  | empty (array : Bool)
  | element (value : JSONDirect.Literal)
  | field (name : Key) (value : JSONDirect.Literal)
  deriving Repr, Lean.ToExpr

def Target.build : Target → Option Object
  | .empty true => some ModuleJSON.Data.Shape.array.base
  | .empty false => some ModuleJSON.Data.Shape.record.base
  | .element lit => do
    let d ← lit.eval
    return ModuleJSON.Data.insert .array 0 ModuleJSON.Data.Shape.array.base
      (Assign.indexKey 0) (.primitive d)
  | .field name lit => do
    let d ← lit.eval
    return ModuleJSON.Data.Shape.record.base.put name (.fresh (.primitive d))

inductive Trap where
  | keys | length | valueOf | define | remove | revoked
  deriving Repr, DecidableEq, Lean.ToExpr

def Trap.method : Trap → Option Key
  | .keys => some (key "ownKeys")
  | .length | .valueOf => some (key "get")
  | .define => some (key "defineProperty")
  | .remove => some (key "deleteProperty")
  | .revoked => none

inductive Expected where
  | user | typeError
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  target : Target
  trap : Trap
  source : Text
  slot : Nat
  whenText : Option Text
  expected : Expected
  count : Option Nat
  deriving Repr, Lean.ToExpr

abbrev coercerId : ObjectId := 2
abbrev coercerFn : ObjectId := 3
abbrev targetId : ObjectId := 4
abbrev trapFn : ObjectId := 5
abbrev handlerId : ObjectId := 6
abbrev proxyId : ObjectId := 7

def blank := ModuleJSON.Data.Shape.record.base

def coercer : Object := blank.put Conversion.valueOfKey (.fresh (.object coercerFn))

def handler (trap : Trap) :=
  match trap.method with
  | some k => blank.put k (.fresh (.object trapFn))
  | none => blank

def realm (trap : Trap) (target : Object) : Store :=
  ⟨ModuleJSON.Data.initial.nodes ++
    [coercer,blank,target,blank,handler trap,blank],()⟩

structure Log where
  returns : List (ObjectId × Text) := []
  writes : List ObjectId := []
  failed : Option Trap := none

abbrev State := Heap Log

def link (trap : Trap) (_ : State) (i : ObjectId) : Proxies.Link :=
  if i = proxyId then
    if trap = .revoked then .revoked else .live targetId handlerId
  else .ordinary

def fault {A : Type} (why : Trap) (s : State) : Outcome Log A :=
  JSONLive.raised {s with extra := {s.extra with failed := some why}}

theorem fault_fresh {A : Type} (why : Trap) (s : State) :
    fault (A:=A) why s =
      (.throwValue (.object s.nodes.length),
        ⟨s.nodes ++ [{prototype := none}],{s.extra with failed := some why}⟩) := rfl

def select (h : State) (owner : ObjectId) (k : Key) : Outcome Log (Option ObjectId) :=
  match h.node owner with
  | none => (.typeError,h)
  | some o =>
    match o.own k with
    | none => (.normal none,h)
    | some (.data (.object fn) ..) =>
      if fn = trapFn then (.normal (some fn),h) else (.typeError,h)
    | _ => (.typeError,h)

theorem selection (trap : Trap) (target : Object) (k : Key) (state : Log)
    (has : trap.method = some k) :
    select (JSONReviver.initial (realm trap target) state) handlerId k =
      (.normal (some trapFn),JSONReviver.initial (realm trap target) state) := by
  have node : (JSONReviver.initial (realm trap target) state).node handlerId =
      some (handler trap) := rfl
  rw [select,node]
  have entry : (handler trap).own k = some (.fresh (.object trapFn)) := by
    rw [handler,has]
    exact Object.own_put _ _ _
  dsimp only
  rw [entry]
  rfl

end JsProof.Test262.JSONTrap
