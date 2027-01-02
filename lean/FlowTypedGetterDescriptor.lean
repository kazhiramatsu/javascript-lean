import Test262TypedGetter
import FlowTypedWindowLookup

/-! Follow the constructor link, read the shared accessor descriptor
and fetch its getter from the newly allocated descriptor object. A
receiver without the required slot fails at call time. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetterComposition
open TypedGetter
open TypedArrayInstances (Getter initial)
open TypedArrayBrands (Store Observation number string)
open TypedArrayStates (Layout targetId firstId bufferId target)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Family Features)
open Flow.Linear (Code fetch effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {g : Getter} {h t : Store} {e : Element} {f : Factory}
  {n off : Nat} {trial : Trial} {p : TypedGetter.Program}
open TypedArrayBrands (abstractId prototypeId property accessor)
open TypedArrayBrandComposition (applied applied_eq)

def locate (g : Getter) : Code Store Observation :=
  .read fun s =>
    require (s.typedArray = some (.object abstractId)) <|
    require (property s (.object abstractId) (.named "prototype") =
      some (.returned (.object prototypeId))) <|
    require (accessor prototypeId g.key = some g.entry) <|
    require (TypedArrayFamily.shared .prototype g.key =
      some (.accessor (some g.entry.id) none false true)) <|
    .write (s.push (.descriptor g.entry)) <|
      .read fun t => fetch (property t (.object s.next) (.named "get")) .done

def Selected (g : Getter) :=
  Trace (locate g) initial (.returned (.object g.entry.id)) (descriptor g)

theorem selected_iff : Selected g ↔ Located g := by
  rw [Selected,Trace,Flow.VM.execution_iff,locate,Runs.read_iff,require_iff,
    require_iff,require_iff,require_iff,Runs.write_iff,Runs.read_iff,Flow.Linear.fetch_done]
  exact ⟨fun ⟨a,b,c,d,r,_⟩ => ⟨a,b,c,d,r⟩,
    fun l => ⟨l.bound,l.base,l.accessorId,l.own,l.get,rfl⟩⟩

def Denied (g : Getter) (h : Store) (i : Objects.ObjectId) :=
  h.slots i = none ∧ Trace (applied (.object g.entry.id) (.object i) []) h (.fail .slot) h

theorem denied_iff {i : Objects.ObjectId} : Denied g h i ↔ Rejected g h i := by
  rw [Denied,Rejected,Trace,Flow.Linear.trace_iff,applied_eq]
  cases TypedArrayBrands.call h (.object g.entry.id) (.object i) [] with
  | none => exact ⟨fun ⟨_,bad⟩ => (nomatch bad),fun ⟨_,bad⟩ => (nomatch bad)⟩
  | some x =>
    constructor
    · rintro ⟨slot,eq⟩
      exact ⟨slot,congrArg some (congrArg Prod.fst (Option.some.inj eq))⟩
    · rintro ⟨slot,eq⟩
      cases eq
      exact ⟨slot,rfl⟩

end JsProof.Test262.TypedGetterComposition
