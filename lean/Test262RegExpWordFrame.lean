import ObjectRegExpWordResults
import Test262RegExpIteratorClone
import Test262IteratorValidate

/-! One generator and its internal matcher. RegExpExec reads the exec
property anew on each active step. This file covers the native function
and non-callable primitive overrides. A callable replacement must be
handled separately. lastIndex updates use ordinary [[Set]]. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.RegExpWord
open Objects
open Values (Number)
open Strings.WordPattern (Cursor Reply Step)
open PrimitiveHome (key)
open StringScripts (getter proto World)
open RegExpIterator (prototype base nextId functionPrototype)
open IteratorObjects (nextKey)

def matcherId : ObjectId := 47
def generatorId : ObjectId := 48
def intrinsic := Objects.Value.object StringMatchIterator.builtinExec
def last := key "lastIndex"
def exec := key "exec"

def holder (v : Objects.Value) :=
  (StringFlags.origin.put (key "constructor") (BoxedBrand.link StringMatchIterator.ctor)).put
    exec (.data v true false true)

def slot (n : Number) : Object :=
  proto StringFlags.prototype [(last,.data (.primitive (.number n)) true false false)]

inductive Builtin : Objects.Value → Prop where
  | native : Builtin intrinsic
  | datum : Builtin (.primitive d)
  | symbol : Builtin (.symbol i)

structure Live (v : Objects.Value) (c : Cursor) (h : World) : Prop where
  generator : h.node generatorId = some (proto prototype)
  owner : h.node prototype = some (IteratorObjects.Kind.regexp.prototype base nextId)
  matcher : h.node matcherId = some (slot c.lastIndex)
  handler : h.node StringFlags.prototype = some (holder v)
  builtin : Builtin v

variable {v : Objects.Value} {h : World} {c : Cursor}

theorem Live.allocated (live : Live v c h) (o : Object) : Live v c (h.allocate o).2 :=
  ⟨Heap.allocate_preserves live.generator _,Heap.allocate_preserves live.owner _,
   Heap.allocate_preserves live.matcher _,Heap.allocate_preserves live.handler _,live.builtin⟩

theorem Live.method (live : Live v c h) :
    Get getter h generatorId nextKey (.object generatorId) 2 (.normal (.object nextId),h) :=
  ⟨_,.parent live.generator rfl rfl (.own live.owner (d := BoxedBrand.link nextId) rfl),.data⟩

theorem Live.reads (live : Live v c h) :
    Get getter h matcherId exec (.object matcherId) 2 (.normal v,h) ∧
    Get getter h matcherId last (.object matcherId) 1
      (.normal (.primitive (.number c.lastIndex)),h) :=
  ⟨⟨_,.parent live.matcher rfl rfl
      (.own live.handler (d := .data v true false true) rfl),.data⟩,
    ⟨_,.own live.matcher
      (d := .data (.primitive (.number c.lastIndex)) true false false) rfl,.data⟩⟩

def store (h : World) (n : Number) := h.setNode matcherId (slot n)

theorem Live.update (live : Live v c h) (d : Cursor) :
    Objects.Set getter h matcherId last (.primitive (.number d.lastIndex)) (.object matcherId) 1
      (.normal true,store h d.lastIndex) ∧ Live v d (store h d.lastIndex) := by
  have old : (slot c.lastIndex).own last =
      some (.data (.primitive (.number c.lastIndex)) true false false) := rfl
  refine ⟨⟨_,.own live.matcher old,.data (.replace live.matcher old)⟩,?_⟩
  exact ⟨(h.node_setNode_other (i := matcherId) (j := generatorId) (by decide) _).trans
      live.generator,
    (h.node_setNode_other (i := matcherId) (j := prototype) (by decide) _).trans live.owner,
    Heap.node_setNode live.matcher _,
    (h.node_setNode_other (i := matcherId) (j := StringFlags.prototype) (by decide) _).trans
      live.handler,live.builtin⟩

inductive Updated (v : Objects.Value) (c : Cursor) (h : World) :
    Option Number → Cursor → World → Prop where
  | skip {d : Cursor} : c.lastIndex = d.lastIndex → Live v d h → Updated v c h none d h
  | write {d : Cursor} : Objects.Set getter h matcherId last (.primitive (.number d.lastIndex))
      (.object matcherId) 1 (.normal true,t) → Live v d t →
      Updated v c h (some d.lastIndex) d t

theorem Live.same (live : Live v c h) {d : Cursor} (same : c.lastIndex = d.lastIndex) :
    Live v d h := by
  exact ⟨live.generator,live.owner,(by rw [← same];exact live.matcher),live.handler,live.builtin⟩

theorem Live.updated (live : Live v c h) (valid : c.valid g s) (step : Step g s c r) :
    ∃ t, Updated v c h r.write r.after t ∧ Live v r.after t := by
  have skip : ∀ d : Cursor, c.lastIndex = d.lastIndex →
      ∃ t, Updated v c h none d t ∧ Live v d t :=
    fun d eq => ⟨h,.skip eq (live.same eq),live.same eq⟩
  have write : ∀ d : Cursor, ∃ t, Updated v c h (some d.lastIndex) d t ∧ Live v d t :=
    fun d => ⟨_,.write (live.update d).1 (live.update d).2,(live.update d).2⟩
  cases step with
  | completed | finished => exact skip .completed rfl
  | @absent n no =>
    cases g with
    | true => exact write .completed
    | false => cases valid.2 rfl;exact skip .completed rfl
  | @present n i u hit =>
    cases g with
    | true => exact write (.ready (i+1))
    | false => cases valid.2 rfl;exact skip .afterSingle rfl

end JsProof.Test262.RegExpWord
