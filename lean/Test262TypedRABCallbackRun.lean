import Test262TypedRABCallbackRead
import Test262IteratorResizeCallbackTrace
import Test262TypedArrayWriteState
import ObjectTypedCallback

/-!
ECMA-262 (2025) §§23.2.3 and 10.4.5. Capture the validated length once.
Each subsequent index Get uses the live byte length, even after the addressed
view became invalid. No HasProperty shortcut applies to the typed methods.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open IteratorResizeCallback (Case Handler Reply Expected)
open IteratorResizeCallback (Physical physical concrete phase handle callbackId)
open TypedArrays.Callback (Plan Traversal)

structure State where
  source : IteratorResizeCallback.State := {}
  output : List Datum := []

abbrev Memory := Heap State

def project (h : Memory) : IteratorResizeCallback.Memory := ⟨h.nodes,h.extra.source⟩
def initial : Memory := ⟨IteratorResizeCallback.initial.nodes,{}⟩
def sink := initial.nodes.length

def invoke (c : Case) (big : Bool) (h : Memory) (arg : Invocation) :
    Option (Outcome State V) := do
  let (reply,t) ← handle big c.handler c.change (project h) arg
  return (reply,⟨t.nodes,⟨t.extra,h.extra.output⟩⟩)

-- The private destination has no alias observable by any callback. The
-- filter profile supports an empty kept list only. No successful filter
-- here can reach the element conversion reserved for map.
def emit (c : Case) (big : Bool) (h : Memory) (i : Nat) (v : V) :
    Option (Outcome State Unit) := do
  guard (decide (c.method = .map ∧ i = h.extra.output.length))
  let .primitive x := v | none
  let .normal d ← TypedArrayWrite.scalar big x | none
  return (.normal (),{h with extra:={h.extra with output:=d::h.extra.output}})

def read (c : Case) (big : Bool) (h : Memory) (i : Nat) :=
  some ((c.plan.read big (project h) i).getD .undef)

def machine (c : Case) (big : Bool) : Plan State :=
  ⟨⟨read c big,invoke c big,emit c big⟩,c.method,owner,callbackId,
   c.request.extra,c.length,sink⟩

def run (c : Case) (big : Bool) := (machine c big).run initial

variable {c : Case} {big : Bool} {z : Trail State} {h : Memory} {e : Element}
    {le : Bool} {before after : Block}

theorem emitted {v i t} (ok : emit c big h i v = some t) :
    c.method = .map ∧ i = h.extra.output.length ∧
    ∃ x d, v = .primitive x ∧ TypedArrayWrite.scalar big x = some (.normal d) ∧
      t = (.normal (),{h with extra:={h.extra with output:=d::h.extra.output}}) := by
  obtain ⟨_,clear,rest⟩ := unpack ok
  obtain ⟨op,pos⟩ := of_decide_eq_true (guarded clear)
  refine ⟨op,pos,?_⟩
  cases v with
  | primitive x =>
    obtain ⟨y,hit,eq⟩ := unpack rest
    cases y with
    | normal d => cases eq; exact ⟨x,d,rfl,hit,rfl⟩
    | _ => cases eq
  | _ => cases rest

theorem start (ok : run c big = some z) :
    Traversal (machine c big) initial (machine c big).loop.begin 0 z ∧
    z.events.length ≤ c.length :=
  TypedArrays.Callback.checked (q:=machine c big) (Nat.le_trans c.bound (by decide)) ok

theorem at_phase (both : Physical c e le before after) (h : Memory) (i : Nat) :
    (machine c (format e).big).hooks.get h i = some
      ((concrete c.view.region e le (phase before after (project h)) i).getD .undef) := by
  rw [IteratorResizeCallback.projected (both.image (project h))]
  rfl

theorem invoke_source {arg out} (ok : invoke c big h arg = some out) :
    handle big c.handler c.change (project h) arg = some (out.1,project out.2) ∧
    out.2.extra.output = h.extra.output := by
  obtain ⟨⟨_,_⟩,ran,eq⟩ := unpack ok
  cases eq
  exact ⟨ran,rfl⟩

theorem during (both : Physical c e le before after) {arg out}
    (ok : invoke c (format e).big h arg = some out) :
    ∃ cell datum, c.handler.cell arg.args = some cell ∧
      IteratorResizeCallback.normalize cell = some datum ∧
      out.1 = .normal (c.handler.answer.value (format e).big cell) ∧
      out.2.extra.source.logRev = datum::h.extra.source.logRev ∧
      (if h.extra.source.resized = false ∧ h.extra.source.logRev.length + 1 = c.change.after then
        Resizable.Resize 0 (phase before after (project h)) (c.change.size*e.bytes) true
          (true,phase before after (project out.2))
       else phase before after (project h) = phase before after (project out.2)) :=
  both.callback (h:=project h) (invoke_source ok).1

theorem visited (both : Physical c e le before after) {event : ArrayCallback.Event}
    (ok : run c (format e).big = some z) (mem : event ∈ z.events) :
    ∃ h pos progress, pos < c.length ∧
      let q := machine c (format e).big
      event = q.event progress (q.index pos)
        ((concrete c.view.region e le (phase before after (project h)) (q.index pos)).getD .undef) := by
  obtain ⟨h,i,s,x,bound,get,record⟩ := TypedArrays.Callback.visited (start ok).1 mem
  rw [at_phase both] at get
  cases get
  exact ⟨h,i,s,bound,record⟩
end JsProof.Test262.TypedRABCallback
