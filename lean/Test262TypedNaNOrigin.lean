import Test262TypedNaNOriginMap
import Test262TypedNaNOriginRead
import Test262TypedSpan

/-!
The first store is direct typed array construction. The second is a
second construction or assignment of the ordered callback results into
a fresh species result. Both receive values from the same unchanged
helper positions. The map source may contain any allowed payloads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features Visits floats)
open TypedArraySetup (factories tracks)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedArrayStates (firstId secondId bufferId)
open TypedStaticStore (record layout)
open TypedNaNCopy (Float Inputs nan count column stock source loaded batch Cases visits
  front back Equal whole)
open TypedSpecies (outputBuffer resultId sourceBuffer)
open TypedSpeciesDefault (fresh)
open TypedNaNCopy (species afterGetter)
open TypedArrays.Species (Produced)

def verify : Program → Bool
  | .twice => decide (sourceBuffer ≠ outputBuffer)
  | .mapped i => decide (i = start.extra.pos)

inductive Second (e : Element) (le : Bool) (r : History) : Program → Prop where
  | direct : TypedCtorNew.Source.allocation e (.list false (column count)) →
      TypedArraySetup.Built (.direct count) e .passthrough →
      Writes (fresh e count) le 0 (column count) (column count) [] r → Second e le r .twice
  | viaMap : i = start.extra.pos →
      TypedSpecies.Inherited (layout count e .passthrough) (.map nan) →
      Produced (species e) (source e) (.size count) TypedSpecies.initial
        (.normal (fresh e count),afterGetter) →
      Mapped →
      Writes (fresh e count) le 0 complete.heap.extra.writes.reverse (column count) [] r →
      Second e le r (.mapped i)

def Observed (e : Element) (le : Bool) (l r : History) (choose : Choice) :=
  let mem := combined choose l r
  Admits (pick choose) r ∧
    (∀ h i, i < count → get h i = some (Snapshot.mk (source e) le mem |>.value i)) ∧
    TypedSpan.Indexed (source e) le mem (column count) ∧
    TypedSpan.Indexed (fresh e count) le mem (column count) ∧
    Equal (front sourceBuffer (count*e.bytes)) (back outputBuffer (count*e.bytes))
      (count*e.bytes) mem

structure Row (p : Program) (e : Element) (le : Bool) : Prop where
  input : Float e
  separate : sourceBuffer ≠ outputBuffer
  run : ∃ l r, Built false (column count) (column count) e .passthrough le l ∧
    Second e le r p ∧ Paired (stock e) (fresh e count) le l r ∧
    (∃ choose, Admits (pick choose) l) ∧ ∀ choose : Choice, Admits (pick choose) l →
      Observed e le l r choose

variable {p : Program} {e : Element} {le : Bool} {l r : History}

theorem observed (left : Built false (column count) (column count) e .passthrough le l)
    (right : Writes (fresh e count) le 0 (column count) (column count) [] r)
    (pair : Paired (stock e) (fresh e count) le l r)
    (choose : Choice) (allowed : Admits (pick choose) l) : Observed e le l r choose := by
  have valid := pair.allowed rfl rfl choose allowed
  refine ⟨valid,?_,TypedSpan.indexed (TypedNaNCopy.size e) (by decide) ?_,
    TypedSpan.indexed (TypedSpeciesDefault.fresh_length ..) (by decide) ?_,compared pair choose⟩
  · intro h i hit
    have seen := TypedNaNCopy.nan_at hit
    rw [get,seen]
    exact congrArg some (left.read allowed seen).symm
  · intro i x hit
    exact left.read allowed hit
  · intro i x hit
    have seen := right.read valid hit
    rw [Nat.zero_add] at seen
    exact seen

theorem row (ok : verify p = true) (kind : Float e) (le : Bool) : Row p e le := by
  obtain ⟨l,built,_,_⟩ := batch kind le
  obtain ⟨r,writes,pair⟩ := counterpart (a:=stock e) (b:=fresh e count) rfl built.writes .empty
  refine ⟨kind,by decide,l,r,built,?_,pair,⟨fun _ => none,built.admits⟩,
    observed built writes pair⟩
  cases p with
  | twice => exact .direct built.source built.allocated writes
  | mapped i =>
    refine .viaMap (of_decide_eq_true ok) (TypedSpecies.lookup _ _) (TypedNaNCopy.constructed e)
      mapped ?_
    rw [mapped.values]
    exact writes

def Passed (p : Program) := Inputs ∧
  ∀ (flags : Features), flags.immutable = false → ∀ half le, Cases (fun e _ => Row p e le)
    half flags.factories

theorem verified {p : Program} (ok : verify p = true) : Passed p :=
  ⟨TypedNaNCopy.inputs,fun _ _ half le => visits half fun _ _ _ kind => row ok kind le⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedNaNOrigin
