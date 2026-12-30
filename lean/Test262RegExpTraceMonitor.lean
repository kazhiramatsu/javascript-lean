import ObjectRegExpSplit
import ObjectDelete
import ObjectProxyDispatch
import ObjectArrayDefine
import ObjectArrayCreate
import Test262SymbolIdentity
import Test262Source
import Test262NumberText

/-! Two observations common to Symbol.split and Symbol.replace.
Install inherited index setters on Array.prototype and expose the ordered
event history independently of the expected assertions. A row keeps the
shared prototype and allocates only the live part of its reset state. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)

abbrev arrayProto := 1
abbrev original := 2
abbrev splitter := 3
abbrev holder := 4
abbrev constructorId := 5
abbrev positions := 6
abbrev results := 7
abbrev setterBase := 18

def observed (i : Nat) : Key × Descriptor :=
  (indexKey i,.accessor none (some (setterBase+i)) false true)

def emptyArray := Arrays.build (some 0) 0 []
def cleared := Arrays.build (some 0) 10 []
def monitored : Object :=
  {cleared with properties := cleared.properties ++ (List.range 10).map observed}

def install (arr : Object) (i : Nat) : Option Object := do
  let (n,w) ← Arrays.lengthOf arr
  if arr.extensible && (arr.own (indexKey i)).isNone then
    Arrays.defineSlot arr n w (indexKey i) (observed i).2
  else none

def release (arr : Object) (i : Nat) : Option Object := do
  let (.normal true,h) ← Deletion.remove (⟨[{},arr],()⟩ : Heap Unit) arrayProto (indexKey i)
    | none
  h.node arrayProto

theorem install_all : (List.range 10).foldlM install emptyArray = some monitored := by rfl

theorem release_all : (List.range 10).foldlM release monitored = some cleared := by rfl

theorem remaining_length : Arrays.lengthOf cleared = some (10,true) := by rfl

inductive Event where
  | flags | global | unicode | last | exec | ctor | species
  | setter (index : Nat) (actual : Objects.Value)
  | run (input : Text)
  | callback (args : List Objects.Value)
  | create (pattern : ObjectId) (flags : Text)
  | result (base : ObjectId) (key : Key)
  deriving DecidableEq, Lean.ToExpr, Repr

def Event.message : Event → Text
  | .flags => Assignments.ascii "get:flags,"
  | .global => Assignments.ascii "get:global,"
  | .unicode => Assignments.ascii "get:unicode,"
  | .last => Assignments.ascii "get:lastIndex,"
  | .exec => Assignments.ascii "get:exec,"
  | .ctor => Assignments.ascii "get:constructor,"
  | .species => Assignments.ascii "get:species,"
  | .setter .. => Assignments.ascii "set:lastIndex,"
  | .run _ => Assignments.ascii "call:exec,"
  | .callback _ => Assignments.ascii "call:replaceFunc,"
  | .create .. => Assignments.ascii "call:constructor,"
  | .result _ (.string s) => Assignments.ascii "get:result[" ++ s ++ [93,44]
  | .result _ (.symbol _) => []

def num (n : Nat) := Objects.Value.primitive (.number (Number.ofNat n))
def str (s : Text) := Objects.Value.primitive (.text s)

structure Match where
  values : List Text
  index : Option Nat := none
  second : Option Text := none
  deriving DecidableEq, Lean.ToExpr, Repr

inductive Reply where
  | miss
  | fresh (data : Match)
  | alias
  deriving DecidableEq, Lean.ToExpr, Repr

structure Input where
  flags : Text
  target : Text
  recorded : List (Option Nat)
  responses : List Reply
  shared : Option Match := none
  deriving DecidableEq, Lean.ToExpr, Repr

structure State where
  flags : Text
  sticky : Text := []
  proxies : List (ObjectId × Match) := []
  n : Nat := 0
  hit : Bool := false
  history : List Event := []
  deriving DecidableEq, Lean.ToExpr, Repr

abbrev World := Heap State

def note (e : Event) (h : World) : World :=
  {h with extra.history := e :: h.extra.history}

theorem note_exact (e : Event) (h : World) :
    (note e h).extra.history.reverse = h.extra.history.reverse ++ [e] := by
  exact List.reverse_cons

def setter : Calls State := fun f self args h =>
  if setterBase ≤ f ∧ f < setterBase + 10 then
    (.normal .undef,{h with extra.hit := true})
  else match self,args with
  | .object i,[v] =>
    if f == 10 && (i == original || i == splitter) then
      (.normal .undef,note (.setter h.extra.n v) h)
    else (.typeError,h)
  | _,_ => (.typeError,h)

theorem would_observe (i : Nat) (lt : i < 10) (r v : Objects.Value) (h : World) :
    setter (setterBase + i) r [v] h = (.normal .undef,{h with extra.hit := true}) := by
  unfold setter
  rw [ite_eq_left ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt _⟩]

end JsProof.Test262.RegExpTrace
