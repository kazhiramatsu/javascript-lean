import Test262DateArgumentSelect
import Test262DateJSONErrors
import Test262DateValueSlot

/-!
A single shared hook function. Its closure environment is updated
between constructor calls. No property is reinstalled. Every call
records the original receiver and exact argument list.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.DateArgument
open Objects Objects.Dates DateJSONCall
open GeneratorMeta (V key)
open DateJSONRealm (realm)
open DateHintRealm (symbol fn)
open Conversion.Exotic (argument)

abbrev Store := World State
def target : V := .object 22
def plain : Object := {prototype := some 7}
def patched := plain.put (.symbol symbol) (.fresh (.object 23))
def base := DateJSONCall.world []
def allocated := (base.push plain none).push fn none
def initial : Store := {allocated with heap := allocated.heap.setNode 22 patched}

structure Ready (w : Store) : Prop where
  date : DateRealm.Live realm .getTime w
  value : TemporalBuiltin.ValueSlot w.heap 1 "valueOf" 18
  named : IntrinsicOwn.HasSlot w.heap 10 (key "toPrimitive") (.data (.symbol symbol) false false false)
  node : w.heap.node 22 = some patched
  function : w.heap.node 23 = some fn
  absent : w.internal 22 = none
  valid : w.heap.extra.invalid = false

theorem ready : Ready initial :=
  ⟨⟨⟨DateHintRealm.owner,rfl,rfl⟩,⟨DateJSONRealm.proto,rfl,rfl⟩,⟨fn,rfl,rfl,rfl⟩,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,
    ⟨DateJSONRealm.proto,rfl,rfl⟩,⟨DateHintRealm.symbols,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

def Installed : Prop :=
    base.heap.node 22 = none ∧ (base.push plain none).heap.node 22 = some plain ∧
    (base.push plain none).heap.node 23 = none ∧ allocated.heap.node 23 = some fn ∧
    IntrinsicOwn.Reads allocated.heap 10 (key "toPrimitive") (.symbol symbol) ∧
    Objects.Set getter allocated.heap 22 (.symbol symbol) (.object 23) target 3
      (.normal true,initial.heap)

theorem installed : Installed :=
  ⟨rfl,rfl,rfl,rfl,IntrinsicOwn.HasSlot.read (show IntrinsicOwn.HasSlot allocated.heap 10
      (key "toPrimitive") (.data (.symbol symbol) false false false) from
        ⟨DateHintRealm.symbols,rfl,rfl⟩),set_iff.mpr rfl⟩

variable {w t : Store}

theorem Ready.keep (pre : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨pre.date.preserved ext,DateRealm.keeps ext pre.value,DateRealm.keeps ext pre.named,
    (ext.2 _ _ pre.node).1,(ext.2 _ _ pre.function).1,
    (ext.2 _ _ pre.node).2.trans pre.absent,(congrArg State.invalid ext.1).trans pre.valid⟩

def update (w : Store) (s : State) : Store := {w with heap := {w.heap with extra := s}}

theorem Ready.state (pre : Ready w) {s : State} (ok : s.invalid = false) :
    Ready (update w s) := by
  have live := pre.date
  exact ⟨⟨live.ctor,live.method,live.function,live.inherited,live.callable,live.invocable,
    live.instantiable,live.base,live.bare⟩,pre.value,pre.named,pre.node,pre.function,pre.absent,ok⟩

def bind (w : Store) (x : V) : Store :=
  {w with heap := register w.heap 23 (.yields x)}
def invoked (w : Store) (x : V) : Store :=
  {w with heap := push (bind w x).heap 23 target [argument none]}

theorem Ready.after (pre : Ready w) (x : V) : Ready (invoked w x) :=
  pre.state (s := (invoked w x).heap.extra) pre.valid

theorem events (w : Store) (x : V) :
    (invoked w x).heap.extra.events = w.heap.extra.events ++ [⟨23,target,[argument none]⟩] := rfl

theorem Ready.load (pre : Ready w) (x : V) :
    ops.conv.get (bind w x).heap 22 (.symbol symbol) =
      some (.normal (.object 23),(bind w x).heap) := by
  have lookup : Get getter (bind w x).heap 22 (.symbol symbol) (.object 22) 4
      (.normal (.object 23),(bind w x).heap) :=
    ⟨_,Search.own pre.node (Object.own_put _ _ _),.data⟩
  change DateJSONCall.read _ _ _ _ = _
  rw [DateJSONCall.read,get_iff.mp lookup]
  have valid : (bind w x).heap.extra.invalid = false := pre.valid
  change (do
    guard (!(bind w x).heap.extra.invalid)
    pure (.normal (.object 23),(bind w x).heap)) = (some ((.normal (.object 23) : Objects.Completion V),(bind w x).heap))
  rw [valid]
  rfl

theorem Ready.called (pre : Ready w) (x : V) :
    Conversion.Exotic.FromObject ops.conv symbol (bind w x).heap 22 none
      (Conversion.Exotic.conclude (.normal x,(invoked w x).heap)) := by
  refine .called (pre.load x) rfl ?_ ?_
  · rfl
  · rfl

abbrev Execute (w : Store) (out : Outcome State Epoch) :=
  Argument.Steps ops.conv symbol w target out

theorem Ready.returned (pre : Ready w) {x c} (rule : Argument.Interpreted x c) :
    Execute (bind w x) (c,(invoked w x).heap) := by
  have miss : (bind w x).slot target = none := by
    change w.slot target = none
    rw [target,World.slot,pre.absent]; rfl
  refine .other miss (.value ?_ rule)
  cases x with
  | object => cases Argument.primitive_iff.mpr rule
  | primitive d => exact pre.called (.primitive d)
  | symbol j => exact pre.called (.symbol j)

theorem Ready.badObject (pre : Ready w) (i : ObjectId) :
    Execute (bind w (.object i)) (.typeError,(invoked w (.object i)).heap) := by
  have miss : (bind w (.object i)).slot target = none := by
    change w.slot target = none
    rw [target,World.slot,pre.absent]; rfl
  exact .other miss (.bad (pre.called (.object i)))

end JsProof.Test262.DateArgument
