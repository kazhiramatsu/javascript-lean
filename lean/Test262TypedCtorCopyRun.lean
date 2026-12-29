import Test262TypedCtorCopyObjects

/-!
The getter observations follow the target's fixed layout. Ordinary
object and backing-store identities use the same source and result
throughout each visit. An incompatible pair stops before the first
per-element conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits address)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open TypedArrays.Construction (Geometry Initialized)
open TypedArrays.Species (big)
open TypedSpeciesDestination (zero zero_filled)
open DataViews (Bytes zeros)
open KeyedTable.Read (take word datum Reader Atom)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open TypedCtorProto.Read (small ending)

open TypedArrays.Copy (target plan geometry Route)
open TypedCtorNew (Access)
open TypedArrayBrands (number)

def LengthRead (e : Element) (n : Nat) :=
  let l : Layout := ⟨e,0,some n⟩
  Access l (n*e.bytes) .length (number n) ∧
  Access l (n*e.bytes) .buffer (.object bufferId)

theorem measured (e : Element) (n : Nat) : LengthRead e n := by
  let l : Layout := ⟨e,0,some n⟩
  have size : (l.record (.live (n*e.bytes))).length = some n := (geometry n).live _ _
  have get := TypedCtorNew.lengths l (n*e.bytes)
  rw [size] at get
  exact get

def check (p : Program) (e d : Element) :=
  let matchKind := big (sourceKind p e) = big d
  match p.post with
  | .shape n _ => decide (matchKind ∧ n = p.count)
  | .prototype _ => decide matchKind
  | .typeError => decide (¬ matchKind)

structure Result (w : Witness) (d : Element) (n : Nat) (le : Bool) : Prop where
  initialized : Initialized d (.copy w) (geometry n)
  returned : Route.reply d destination (plan w d) = .normal (target d n destination)
  receiver : (target d n destination).id ≠ w.id
  buffer : (target d n destination).view.buffer ≠ w.view.buffer
  length : (target d n destination).length = some n
  getters : LengthRead d n
  memory : ∃ h, CopiedValues w d n le h ∧ Visible w.view.element d n le h

def Verified (p : Program) (e : Element) (f : Factory) (le : Bool) (d : Element) :=
  let w := source p e f
  match p.post with
  | .shape n separate =>
    Result w d n le ∧ (separate = true → w.view.buffer ≠ (target d n destination).view.buffer)
  | .prototype isNull => Result w d p.count le ∧ DefaultBuffer isNull w d
  | .typeError =>
    plan w d = Route.mismatch (p.count*d.bytes) ∧
    Route.reply d destination (plan w d) = Completion.typeError

variable {p : Program} {e : Element} {f : Factory} {le : Bool} {d : Element}

theorem result (ready : SourceReady p e f le) (same : big (sourceKind p e) = big d) :
    Result (source p e f) d p.count le := by
  obtain ⟨_,_,len,apart,diff⟩ := ready
  have init : Initialized d (.copy (source p e f)) (geometry p.count) := .copied len same
  have run := TypedArrays.Copy.returned init destination
  obtain ⟨bytes,mem⟩ := copied init diff le
  exact ⟨init,run.1,Ne.symm apart,Ne.symm diff,run.2,measured d p.count,
    bytes,mem,visible _ _ _ _ _⟩

theorem verified (ready : SourceReady p e f le) (ok : check p e d = true) :
    Verified p e f le d := by
  dsimp only [Verified,check] at ok ⊢
  cases post : p.post <;> rw [post] at ok
  case shape n sep =>
    obtain ⟨same,count⟩ := of_decide_eq_true ok
    subst n
    have run := result (d:=d) ready same
    exact ⟨run,fun _ => Ne.symm run.buffer⟩
  case prototype isNull =>
    have run := result (d:=d) ready (of_decide_eq_true ok)
    exact ⟨run,defaultBuffer _ run.initialized⟩
  case typeError =>
    exact TypedArrays.Copy.rejects (n:=p.count) (e:=d)
      ready.2.2.1 (of_decide_eq_true ok) destination
end JsProof.Test262.TypedCtorCopy
