import FlowTypedImmutablePrepare
import FlowTypedImmutableAccess
import Test262TypedImmutableSpecies

/-! An immutable input remains readable. Its factory is independent
of the result factory, which always transfers its own storage. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableSpeciesFlow
open TypedImmutableSpecies (Event Method Memory point receiver plan answer filtered collected
  getter rangeOps query cut sliced Before requesting)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Immutable (World Access)
open Flow.Linear (Code effect machine fetch)
open Flow (Runs)
open DataViewFlow (Trace)
open Values (Datum)
open ByteConversions (Column)
open TypedImmutableGate (full)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features Family)
variable {a : Snapshot} {e : Element} {op : Method} {w : World} {f : Factory}
  {h t : Memory} {u v : TypedImmutableSpecies.State} {n : Nat} {x y : Datum} {le : Bool}
  {xs ys : Column} {p : TypedImmutableSpecies.Program}
open TypedImmutableSpecies (sample projected Source Allocated readableView)
open ImmutableTrial (Moved moved_iff)
open Flow.TypedLocks (Realm inspect inspect_iff)

def Built (e : Element) (le : Bool) (xs : Column) (f : Factory) (a : Snapshot) :=
  (∃ mem, TypedFill.Initialized (sample xs) e f le mem ∧ a = (sample xs).snapshot e f le mem) ∨
  (f = .immutable ∧ ∃ w, Moved e le xs w ∧ a = ⟨full e xs.length 1,le,w.bytes⟩)

theorem built_iff : Built e le xs f a ↔ Allocated e le xs f a := by
  constructor
  · rintro (⟨_,ok,rfl⟩|⟨rfl,_,ok,rfl⟩)
    · exact .mutable (TypedFill.initialized_iff.mp ok)
    · exact .frozen (moved_iff.mp ok)
  · intro ok
    cases ok with
    | mutable ready => exact .inl ⟨_,TypedFill.initialized_iff.mpr ready,rfl⟩
    | frozen ready => exact .inr ⟨rfl,_,moved_iff.mpr ready,rfl⟩

def Input (e : Element) (le : Bool) (xs : Column) (f : Factory) (a : Snapshot) :=
  Built e le xs f a ∧ a.record.view.element = e ∧ a.record.length = some xs.length ∧
    (∀ i v, ByteConversions.atIndex xs i = some v → a.value i = .primitive v) ∧
    TypedStorage.Indexed (receiver a) a.little (projected a).bytes xs

theorem input_iff : Input e le xs f a ↔ Source e le xs f a :=
  ⟨fun ⟨bx,k,n,r,j⟩ => ⟨built_iff.mp bx,k,n,r,TypedStorage.indexed_iff.mp j⟩,
    fun ok => ⟨built_iff.mpr ok.made,ok.kind,ok.size,ok.read,TypedStorage.indexed_iff.mpr ok.indexed⟩⟩

def realm (a : Snapshot) (f : Factory) : Realm Unit :=
  ⟨fun _ i => if i = 0 then some (receiver a).view else none,
    fun _ _ => (receiver a).capacity,fun _ _ => decide (f = .immutable)⟩

def Readable (a : Snapshot) (f : Factory) :=
  ∃ r, Trace (inspect (realm a f) .read (.object 0)) () r () ∧
    r.completion = some (.normal (receiver a))

theorem readable_iff : Readable a f ↔ readableView a f := by
  constructor
  · rintro ⟨r,h,k⟩
    cases (inspect_iff.mp h).1
    exact k
  · exact fun ok => ⟨_,inspect_iff.mpr ⟨rfl,rfl⟩,ok⟩

end JsProof.Test262.ImmutableSpeciesFlow
