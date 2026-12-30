import ObjectLiteralProtocolPrelude
import ObjectTag

/-! A strict algorithm call to a lexical arrow creates a fresh object
and its own method on each iteration. Observe the subsequent method
used by ToString. In the valueOf-only case the inherited toString
performs the ordinary @@toStringTag lookup before choosing a tag. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralProtocol
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open LiteralCursor (heap)
open LiteralMatrix (Source)
open Strings.Protocol (Input Edition)

inductive Own where
  | stringMethod | valueMethod
  deriving Repr, Lean.ToExpr, DecidableEq

def Own.key : Own → Key
  | .stringMethod => Conversion.toStringKey
  | .valueMethod => Conversion.valueOfKey

inductive Event where
  | arrow (newId : ObjectId) (args : List Value)
  | ownCall (receiver method : ObjectId)
  | inherited (receiver : ObjectId)
  deriving Repr, Lean.ToExpr, DecidableEq

abbrev Log := List Event
abbrev State := Heap Log

def fn : Object := {prototype := some 4}

def start : State :=
  ⟨[{properties := [(Conversion.toStringKey,.data (.object 1) true false true)]},fn,fn,
    {prototype := some 0},{prototype := some 0}],[]⟩

def resultObject (mode : Own) (method : ObjectId) : Object :=
  {prototype := some 0,properties := [(mode.key,.fresh (.object method))]}

def note (h : State) (e : Event) := {h with extra := e :: h.extra}

def produce (mode : Own) (h : State) (args : List Value) : Outcome Log Value :=
  let (i,u) := h.allocate (resultObject mode (h.nodes.length + 1))
  let (_,v) := u.allocate fn
  (.normal (.object i),note v (.arrow i args))

def noneCalled : Calls Log := fun _ _ _ h => (.typeError,h)

def tagging : Tagging.Operations Log where
  realm := ⟨0,fun _ => none,fun l _ _ => l⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k v := Objects.get noneCalled h i k v 3

def invoke (mode : Own) (h : State) : Value → Value → List Value → Option (Outcome Log Value)
  | .object 2,.primitive .undef,args => some (produce mode h args)
  | .object 1,.object i,[] =>
    Tagging.run tagging (note h (.inherited i)) (.object i)
  | .object method,.object i,[] =>
    if method = i+1 ∧ 5 ≤ i ∧ h.node i = some (resultObject mode method) ∧
        h.node method = some fn then
      some (.normal (.primitive (.number (.ofNat 1))),note h (.ownCall i method))
    else none
  | _,_,_ => none

def callable (h : State) : Value → Bool
  | .object id => decide (h.node id = some fn)
  | _ => false

def one (x : Number) : Option Text :=
  if x = .ofNat 1 then some [49] else none

def actions (mode : Own) : Protocol.Ops Log where
  strings := ⟨⟨one,fun _ => none,fun _ => none⟩,
    ⟨fun h i k => Objects.get noneCalled h i k (.object i) 3,callable,invoke mode⟩,
    1,fun _ _ => none⟩
  symbol := fun hook => symbols hook + 2
  primitiveGet := fun h v k => Objects.get noneCalled h 3 k v 2

theorem fresh (mode : Own) (h : State) (args : List Value) :
    h.node h.nodes.length = none ∧
    (produce mode h args).2.node h.nodes.length =
      some (resultObject mode (h.nodes.length+1)) := by
  let o := resultObject mode (h.nodes.length+1)
  exact ⟨h.allocate_fresh o,Heap.allocate_preserves (h.node_allocate o) fn⟩

theorem unit_value (yes : one n = some s) :
    n.finiteUnits = some (false,1*2^1074) ∧ s = [49] := by
  rw [one] at yes
  split at yes
  next same => cases yes; rw [same]; exact ⟨Number.natural_exact (by decide),rfl⟩
  next => cases yes

end JsProof.Objects.LiteralProtocol
