import Test262TypedWindowAliasSyntax

/-!
Connect the prepared view to the inherited method, converted bounds,
native species, distinct identity, concrete byte store and reads of the
unchanged source. The constructor sees the actual source properties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Filled region)
open TypedSetCopy (Contents)
open TypedArrays.Window (Method Request Span Bound)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedWindow (output op rebase post)
open TypedArraySetup (factories tracks)

def window (a : Input) (q : Probe) (f : Factory) := q.span a.cells.length (tracks f)

def finalStore (a : Input) (q : Probe) (e : Element) (f : Factory) (mem : Bytes) :=
  post (original a e f) (window a q f) (rebase mem) q.method

structure Executed (a : Input) (q : Probe) (e : Element) (f : Factory)
    (le : Bool) (mem : Bytes) : Prop where
  prepared : TypedArrayIndex.Prepared a.sample e f le mem
  found : TypedSpecies.Inherited (a.sample.request.layout e f) (op q.method)
  cast : ∃ t, TypedArrays.Window.Prepared (TypedWindow.ops .absent) (original a e f)
    q.request TypedWindow.initial (.normal (window a q f),t)
  bounds : Bound (window a q f) a.cells.length
  metadata : Metadata q.added
  created : Created (original a e f) (window a q f) q.method q.added
  moved : TypedWindow.Movement (original a e f) (window a q f) a.cells.length
    (rebase mem) q.method
  size : (output (original a e f) (window a q f) q.method).length =
    some (a.cells.length - q.start)
  stable : ∀ i, finalStore a q e f mem sourceBuffer i = mem TypedArrayStates.bufferId i
  source : Contents (original a e f) le (finalStore a q e f mem) a.cells

variable {a : Input} {q : Probe} {e : Element} {f : Factory} {le : Bool} {mem : Bytes}

theorem executed (ready : TypedArrayIndex.Prepared a.sample e f le mem)
    (plan : q.plan a.cells.length (tracks f) = true) : Executed a q e f le mem := by
  rw [Probe.plan] at plan
  cases ran : TypedWindow.evaluate .absent a.cells.length (tracks f) q.request with
  | none => rw [ran] at plan;cases plan
  | some pair =>
    rw [ran] at plan
    obtain ⟨ans,t⟩ := pair
    cases ans with
    | normal cut =>
      have eq : cut = window a q f := of_decide_eq_true plan
      rw [eq] at ran
      have cast := (TypedWindow.evaluated ready).mp ran
      have bounds := TypedArrays.Window.bounded (TypedSpecies.length ready) cast
      have make := TypedWindow.constructed bounds e f q.method
      have stable := TypedWindow.stable a e f (window a q f) mem q.method
      refine ⟨ready,TypedSpecies.lookup _ _,⟨_,cast⟩,bounds,metadata q.added,created make _,
        TypedWindow.moved ready bounds _,make.length,stable,?_⟩
      apply reindexed (h:=rebase mem) (t:=finalStore a q e f mem)
        (original a e f) le a.cells (fun i => (stable i).symm)
      exact fun i x hit => ready.liveValue rfl i hit
    | _ => cases plan
end JsProof.Test262.TypedWindowAlias
