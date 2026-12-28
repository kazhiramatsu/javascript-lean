import Test262TypedJoinDetachRead

/-!
A single separator call changes the receiver's backing store. Model that
boundary as a pre-call witness followed by a post-call snapshot. The
separator conversion has no access to the later numeric reads.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)
open TypedArraySetup (Detached)
open TypedJoin (ReadFrom fold)
open TypedRange (Lookup)

def source : V := .object 1

def initial : Heap Nat :=
  ⟨[{},({prototype:=some 0} : Object).put Conversion.toStringKey (.fresh (.object 2)),{}],0⟩

def changed : Heap Nat := {initial with extra:=1}

def invoke (s : Text) : Calls Nat := fun fn self args h =>
  if fn = 2 ∧ self = source ∧ args = [] then
    (.normal (.primitive (.text s)),{h with extra:=h.extra+1})
  else (.typeError,h)

def coercion (s : Text) : Conversion.Operations Nat where
  get h i k := get (invoke s) h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 2)
  call h v self args := do
    let .object i := v | none
    return invoke s i self args h

def ops (s : Text) (after : Snapshot) := TypedJoin.ops (coercion s) after

theorem single (s : Text) :
    Conversion.Exotic.Converts (coercion s) Symbols.Constant.toPrimitive.id
      initial (some .string) source (.normal (.primitive (.text s)),changed) :=
  Conversion.Exotic.run_iff.mp rfl

theorem delimiter (s : Text) (after : Snapshot) (valid : Strings.allowed s = true) :
    ArrayJoin.delimiter (ops s after) initial source = some (.normal s,changed) := by
  have render : TypedJoin.codec.asText (.primitive (.text s)) = some (.normal s) := by
    rw [Strings.Codec.asText,Strings.Codec.render]
    dsimp only [Bind.bind,Option.bind]
    rw [ite_eq_left valid]
    rfl
  exact Strings.coerce_iff.mpr (.value (single s) render)

def Executed (before : Witness) (after : Snapshot) (sep result : Text) :=
  before.id = after.record.id ∧ before.view = after.record.view ∧
  Joined (ops sep after) before initial source (.normal result,changed) ∧
  (∀ other, Joined (ops sep after) before initial source other →
    other = (.normal result,changed))

theorem executed {before : Witness} {after : Snapshot} {xs : Column} {sep result : Text}
    (obj : before.id = after.record.id) (view : before.view = after.record.view)
    (old : before.length = some xs.length)
    (valid : Strings.allowed sep = true) (read : Indexed after.record after.little after.bytes xs)
    (output : fold sep 0 [] xs = some result) : Executed before after sep result := by
  have trace := TypedJoin.visited (h:=changed) (conv:=coercion sep)
    (TypedJoin.readFrom (a:=after) read) (Nat.zero_add _).symm output
  have hit : Joined (ops sep after) before initial source (.normal result,changed) := by
    refine .live old (.normal (delimiter sep after valid) ⟨xs.length,?_⟩)
    rw [obj];exact trace
  exact ⟨obj,view,hit,fun _ other => TypedArrays.Join.deterministic other hit⟩

theorem repeated {d x : Datum} {n i : Nat}
    (hit : atIndex (List.replicate n d) i = some x) : x = d := by
  induction n generalizing i with
  | zero => cases hit
  | succ n ih =>
    rw [List.replicate_succ] at hit
    cases i with
    | zero => cases hit;rfl
    | succ i => exact ih hit

theorem missing {a : Snapshot} {n : Nat}
    (gone : a.record.capacity = .detached) (small : n ≤ 10) :
    Indexed a.record a.little a.bytes (List.replicate n .undef) := by
  intro i x hit S fn h fuel
  have bound := TypedArrayIndex.in_range.mp ⟨_,hit⟩
  rw [List.length_replicate] at bound
  rw [repeated hit]
  have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le bound small)
  exact (TypedArrayIndex.detached_absent key.canonical (a:=a) gone h fuel).2.2 _ _
end JsProof.Test262.TypedJoinDetach
