import ObjectTypedSortSchedule
import Test262TypedSortPlan

/-!
Prove that assigning the writable primitive prototype method succeeds.
Calling the replacement would set the flag. The default ordering has a
numeric key for every input and leaves that flag unchanged on any schedule.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurface
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)
open TypedArrayIndex (Classified fetch)
open TypedCtorNew (Source Made)
open TypedColumn (ready built witness input normalize)

namespace Override
open TypedArrays
abbrev State := Heap Bool

def fn := 5
def site (fam : Family) := if fam = .big then 2 else 1
def member := key "toString"
def proto (id : Nat) : Object :=
  ({prototype:=some 0} : Object).put member (.data (.object id) true false true)

def before : State := ⟨[{},proto 3,proto 4,{},{},{}],false⟩
def after (f : Family) := before.setNode (site f) (proto fn)

def call : Calls Bool := fun id _ _ h =>
  if id = fn then (.normal .undef,{h with extra:=true}) else (.typeError,h)

def fallback (f : Family) : Order.Access State := fun s q =>
  match get call s (site f) member q.1 2 with
  | some (.normal (.object i),h) => some (false,(call i q.1 [] h).2)
  | _ => none

structure Installed (f : Family) : Prop where
  changed : Objects.Set call before (site f) member (.object fn) (.object (site f)) 2
    (.normal true,after f)
  observable : ∀ v, Objects.Get call (after f) (site f) member v 2
    (.normal (.object fn),after f)
  untouched : (after f).extra = false
  control : ∀ q, fallback f (after f) q = some (false,{after f with extra:=true})

theorem installed (f : Family) : Installed f := by
  cases f <;> exact ⟨Objects.set_iff.mpr rfl,fun _ => Objects.get_iff.mpr rfl,
    rfl,fun _ => rfl⟩

def exercise (xs ys : Column) : TypedSort.Row := ⟨xs,.once,ys⟩

def Sorted (f : Family) (xs ys : Column) (e : Element) (k : Factory) (le : Bool) :=
  let w := witness true xs e k
  let q := ((input true xs).sample e).request
  let cmp := TypedSort.Comparator.omitted
  TypedSort.Opens cmp (q.layout e k) (q.capacity e) ∧
  ∃ raw s t, TypedColumn.Built true xs raw e k le s ∧
    TypedSort.Completes w le cmp raw ys s t (.normal target) ∧
    (∀ pick, Admits pick t → TypedWith.Image (TypedSort.snap w le t pick) ys) ∧
    ∀ queries, Order.Allowed raw queries →
      ∃ answers, Order.compareAll (cmp.keyer w.view.element) (fallback f) (after f) queries =
        some (answers,after f)

theorem sorted {f : Family} {xs ys : Column} {e : Element} {k : Factory} {flags : Features}
    (legal : TypedSort.valid true e (exercise xs ys) = true)
    (chosen : k ∈ ({flags with immutable:=false}).factories) (le : Bool) :
    Sorted f xs ys e k le := by
  obtain ⟨entry,_,raw,s,t,setup,run,_⟩ := TypedSort.invoke (flags:={flags with immutable:=false})
    legal (fun _ => rfl) chosen le
  have proof := run.identity.2
  refine ⟨entry .omitted,raw,s,t,setup,run,proof.returned.image,?_⟩
  intro queries available
  obtain ⟨answers,noFallback⟩ := Order.schedule proof.permutation available
  exact ⟨answers,noFallback _ _ _⟩

end Override
end JsProof.Test262.TypedInPlaceSurface
