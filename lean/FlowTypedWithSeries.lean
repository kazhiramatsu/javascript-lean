import FlowTypedWithArguments
import FlowClassEvents

/-! Carry the conversion heap through repeated calls. Successful
conversion receipts require a fresh copy with its own physical writes.
Exception receipts retain their newly allocated error identity. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithComposition
open TypedWith
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open ByteConversions (Column)
open Values (Datum)
open DataViewFlow (Trace)
open Flow.Linear (Code effect ask ask_iff)
open Flow (Runs)
variable {a : Snapshot} {w : Witness} {i k n : Nat} {le : Bool} {v x y : Datum} {ys : Column}
  {s t : Objects.DataViews.History}
open GeneratorMeta (V num str)
open Flow.TypedRanges (Decision replacement replacement_iff)
open TypedRangeComposition (port callable models)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
variable {m : TypedWith.Mode} {c : TypedWith.Call} {h u : TypedWith.Memory}
  {out : Objects.Completion Decision} {area : TypedWith.Area} {p : TypedWith.Program}
variable {cs ds : List TypedWith.Call} {rows : List Receipt}

inductive Accepted (a : Snapshot) (m : TypedWith.Mode) (h : TypedWith.Memory)
    (c : TypedWith.Call) : Objects.Completion Decision → Prop where
  | normal {ys : Column} {v : Datum} {n k : Nat} : m ≠ .abrupt → c.result = some ys → Produced a n k v ys →
      Accepted a m h c (.normal (.copy n k v))
  | thrown : m = .abrupt → c.result = none → h.node h.nodes.length = none →
      (advance m h).node h.nodes.length = some {prototype:=some 5} →
      (advance m h).extra = (1,.object 3,[])::h.extra →
      Accepted a m h c (.throwValue (.object h.nodes.length))

theorem accepted_iff :
    (∃ out, Trace (issue a m c) h (out,advance m h) (advance m h) ∧ Accepted a m h c out) ↔
      Completed a m h c := by
  constructor
  · rintro ⟨out,run,ok⟩
    have checked := (issue_iff.mp run).1
    cases ok with
    | normal nz arr copy => exact .success nz arr checked (produced_iff.mp copy)
    | thrown eq no fresh proto order => exact .threw eq no checked fresh proto order
  · intro old
    cases old with
    | success nz arr checked copied =>
      exact ⟨_,issue_iff.mpr ⟨checked,rfl⟩,.normal nz arr (produced_iff.mpr copied)⟩
    | threw eq no checked fresh proto order =>
      exact ⟨_,issue_iff.mpr ⟨checked,rfl⟩,.thrown eq no fresh proto order⟩

def Matches (a : Snapshot) (m : TypedWith.Mode) :
    TypedWith.Memory → List TypedWith.Call → List Receipt → Prop
  | _,[],[] => True
  | h,c::cs,(result,post)::tail =>
    post = advance m h ∧ Accepted a m h c result ∧ Matches a m post cs tail
  | _,_,_ => False

def Sequence (a : Snapshot) (m : TypedWith.Mode) (h : TypedWith.Memory) (cs : List TypedWith.Call) :=
  ∃ rows final, Trace (Flow.Events.compile (issue a m) cs) h rows final ∧ Matches a m h cs rows

theorem sequence_iff : Sequence a m h cs ↔ Replayed a m h cs := by
  constructor
  · induction cs generalizing h with
    | nil => exact fun _ => .done
    | cons head tail ih =>
      rintro ⟨_,last,ran,ok⟩
      obtain ⟨⟨out,post⟩,mid,rest,one,later,rfl⟩ := Flow.Events.cons.mp (Flow.VM.execution_iff.mp ran)
      obtain ⟨rfl,accepted,more⟩ := ok
      have trace := Flow.VM.execution_iff.mpr one
      obtain ⟨_,rfl⟩ := issue_iff.mp trace
      exact .step (accepted_iff.mp ⟨out,trace,accepted⟩)
        (ih ⟨rest,last,Flow.VM.execution_iff.mpr later,more⟩)
  · intro old
    induction old with
    | done => exact ⟨[],_,.refl,True.intro⟩
    | step ready _ ih =>
      obtain ⟨out,one,accepted⟩ := accepted_iff.mpr ready
      obtain ⟨tail,last,later,more⟩ := ih
      exact ⟨(out,_)::tail,last,Flow.VM.execution_iff.mpr (Flow.Events.cons.mpr
        ⟨_,_,_,Flow.VM.execution_iff.mp one,Flow.VM.execution_iff.mp later,rfl⟩),rfl,accepted,more⟩

theorem trace_append :
    Trace (Flow.Events.compile (issue a m) (cs ++ ds)) h rows u ↔
      ∃ first mid last, Trace (Flow.Events.compile (issue a m) cs) h first mid ∧
        Trace (Flow.Events.compile (issue a m) ds) mid last u ∧ rows = first ++ last :=
  Flow.Events.trace_append

end JsProof.Test262.TypedWithComposition
