import FlowResizeStableEntry
import FlowTypedRABSequenceBatch

/-! Borrowed Array methods expose exactly the loop's invocation log.
Each listed index is located in the original traversal and is read
against the byte block at that point in the command sequence. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeStable
open IteratorStable (Handler Query Expected Context converted increment collected resultId)
open IteratorResizeCallback (State Memory initial callbackId concrete)
open IteratorRegrow (Views)
open IteratorResize (Buffer Image Region)
open Flow.Linear (Code machine effect fetch require require_iff insist test isolate)
open Flow (Runs)
open Objects.ArrayCallback (Method Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Iteration
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {q : Query} {m : Method} {fn : Handler} {c : Context} {vs : Views}
  {s : Buffer} {e : Element} {le big : Bool} {b : Block}
  {i n : Nat} {v : V} {h t : Memory} {out : Trail IteratorResizeCallback.State}
open Flow.Callback
open IteratorStable (Ran Seen Inspected)
open IteratorResizeCallback (live selected)
open Objects.ArrayCallback (Event Prefix)

def call (q : Query) (vs : Views) (s : Buffer) (big : Bool) : Call :=
  Entry.invoke q (q.ops vs s big) q.request 8

theorem calls_iff :
    Compared (call q vs s big) q out ↔ Ran q vs s big out := by
  have impl : Entry.Implements closure q (q.ops vs s big) := invoke q
  rw [Compared,issued_iff,call,Entry.invoke_iff impl,observed_iff]
  constructor
  · rintro ⟨⟨other,run,bound,eq,state⟩,post⟩
    rw [List.append_nil] at state
    cases Typed.equal eq state.symm
    exact ⟨run,bound,post⟩
  · intro ok
    exact ⟨⟨out,ok.calls,ok.limit,rfl,by rw [List.append_nil]⟩,ok.post⟩

def slot (r : Region) (e : Element) (le : Bool) (i : Nat) : Code Block (Option V) :=
  .read fun b => if live (r.record e b) i then
    (ResizeAccess.read r e le i).bind fun x => .done (some x)
  else .done none

theorem slot_iff {r : Region} {v : Option V} :
    Trace (slot r e le i) b v b ↔ concrete r e le b i = v := by
  rw [Trace,Flow.Linear.trace_iff,slot,effect,concrete]
  cases hit : live (r.record e b) i with
  | false =>
    change some (none,b) = some (v,b) ↔ none = v
    rw [Option.some.injEq,Prod.mk.injEq]
    exact and_iff_left rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    rw [Flow.Linear.sequence,ResizeAccess.read,effect,hit]
    let x := ForOf.Resize.load e le (r.offset+i) b
    change some (some x,b) = some (v,b) ↔ some x = v
    rw [Option.some.injEq,Prod.mk.injEq]
    exact and_iff_left rfl

def Located (q : Query) (vs : Views) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (ev : Event) :=
  let loop := q.loop vs s (format e).big
  ∃ h p pos, Prefix loop (q.start vs s) loop.begin 0 h p pos ∧
    pos < q.length vs s ∧ ev.index = loop.window.index pos ∧
    ∃ value, Trace (slot (vs.get q.view) e le ev.index) b value b ∧
      ev.slot = .normal (selected q.method value)

theorem located_iff {ev : Event} :
    Located q vs s e le b ev ↔ Seen q vs s e le b ev := by
  constructor
  · rintro ⟨h,p,j,path,lt,eq,v,ran,last⟩
    exact ⟨h,p,j,path,lt,eq,by rw [slot_iff.mp ran];exact last⟩
  · rintro ⟨h,p,j,path,lt,eq,last⟩
    exact ⟨h,p,j,path,lt,eq,_,slot_iff.mpr rfl,last⟩

end JsProof.Test262.ResizeStable
