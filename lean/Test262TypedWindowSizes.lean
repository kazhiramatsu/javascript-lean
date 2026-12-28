import Test262TypedWindowSizesProperties

/-!
One checked body covers every call from the source, in order,
including the explicit own-property query on empty windows.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowSizes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)

open TypedWindow (Row Observed output post rebase Roster roster)
open TypedArrayInstances (Getter)
open TypedArrayStates (target)
open TypedArrayFamily (projection address)

open TypedRange (Sequence)
open TypedWindow (Successful)

def Program.row (p : Program) (q : Request) : Row := ⟨q,p.expected⟩
def Program.base (p : Program) : TypedWindow.Program := ⟨.absent,p.input,p.requests.map p.row⟩

def verify (p : Program) := TypedWindow.verify p.base

def Results (p : Program) (e : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (q : Request) :=
  let w := original p.input e f
  ∃ cut t, Observed p.input e f le mem .absent (p.row q) cut t ∧
    Length (output w cut q.method) p.expected.length ∧
    (p.expected = [] → Absent (output w cut q.method) le (post w cut (rebase mem) q.method))

structure Passed (p : Program) : Prop where
  nonempty : p.requests ≠ []
  run : Roster p.input.family (fun e f => ∀ le, ∃ mem,
    TypedArrayIndex.Prepared p.input.sample e f le mem ∧
      Sequence (Results p e f le mem) p.requests)

theorem strengthen {p : Program} {e : Element} {f : Factory} {le : Bool}
    {mem : Bytes} {qs : List Request}
    (seen : Sequence (Successful p.input .absent e f le mem) (qs.map p.row)) :
    Sequence (Results p e f le mem) qs := by
  induction qs with
  | nil => exact .done
  | cons q qs ih =>
    cases seen with
    | next head tail =>
      obtain ⟨cut,t,observed⟩ := head
      refine .next ⟨cut,t,observed,length observed.size,?_⟩ (ih tail)
      intro empty
      exact absent (observed.size.trans (congrArg some (congrArg List.length empty)))

theorem extend {α : Type} {P Q : α → Prop} {xs : List α} (seq : Sequence P xs)
    (step : ∀ x, P x → Q x) : Sequence Q xs := by
  induction seq with
  | done => exact .done
  | next head _ ih => exact .next (step _ head) ih

theorem refineRoster {k : Family} {P Q : Element → Factory → Prop} (all : Roster k P)
    (step : ∀ e f, P e f → Q e f) : Roster k Q := by
  intro flags env half
  refine extend (all flags env half) (fun f old => TypedArrayFamily.visits_iff.mpr ?_)
  exact fun e seen => step e f (TypedArrayFamily.visits_iff.mp old e seen)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨nonempty,done⟩ := TypedWindow.verified (p:=p.base) ok
  refine ⟨?_,?_⟩
  · intro empty
    apply nonempty
    change p.requests.map p.row = []
    rw [empty];rfl
  · refine refineRoster done (fun e f run le => ?_)
    obtain ⟨mem,ready,seen⟩ := run le
    exact ⟨mem,ready,strengthen seen⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedWindowSizes
