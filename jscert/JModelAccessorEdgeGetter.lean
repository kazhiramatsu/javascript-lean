import JModelAccessorEdgeProbe

/-! Only the species trial invokes the getter on the original holder.
The missing setter leaves the holder intact. The trial and both reads
are at the same heap and both reads return that very receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AccessorEdge
open Objects (Heap ObjectId Object Descriptor Key Calls)
open Test262
open Test262.AccessorSurface
variable {s : Slot} {h t u : Heap Unit} {i j : ObjectId} {k : Key}
open Test262.PropertyComposition (observe observe_iff assign assign_iff)

def quiet : Hooks := fun _ => .done ()

theorem see {call : Calls Unit} {v : Objects.Value} :
    Executes (observe call i k v true) h t ↔
    Objects.Get call h i k (.object i) 1 (.normal v,t) := by
  constructor
  · intro run
    obtain ⟨_,got,eq⟩ := observe_iff.mp (executes.mp run quiet)
    cases (Properties.same_iff _ _).mp eq
    exact got
  · intro got
    exact executes.mpr (fun _ => observe_iff.mpr ⟨_,got,(Properties.same_iff _ _).mpr rfl⟩)

structure Species (s : Slot) (h : Heap Unit) : Prop where
  allowed : s.species = true
  found : Objects.Search h 1 s.key 1 (some ⟨1,getterDesc⟩)
  called : receiver 2 (.object 1) [] h = (.normal (.object 1),h)
  before : Executes (observe receiver 1 s.key (.object 1) true) h h
  refused : Executes (assign receiver 1 s.key trial false) h h
  after : Executes (observe receiver 1 s.key trial false) h h
  retained : Objects.Get receiver h 1 s.key (.object 1) 1 (.normal (.object 1),h)

theorem species (cap : Captured s h j) : SpeciesWrite s h ↔ Species s h := by
  constructor
  · rintro ⟨ok,old,changed,seen,put,readback,diff,endTrial⟩
    rcases endTrial with ⟨bad,_⟩ | ⟨_,rfl⟩
    · cases bad
    have retained := readback.deterministic old
    cases retained
    have snap := captured.mpr cap
    exact ⟨ok,.own snap.holder snap.own,rfl,see.mpr old,
      executes.mpr (fun _ => assign_iff.mpr put),
      executes.mpr (fun _ => observe_iff.mpr ⟨_,readback,diff⟩),readback⟩
  · intro test
    obtain ⟨v,readback,eq⟩ := observe_iff.mp (executes.mp test.after quiet)
    exact ⟨test.allowed,see.mp test.before,h,v,assign_iff.mp (executes.mp test.refused quiet),
      readback,eq,.inr ⟨rfl,rfl⟩⟩

end JsProof.JSCert.Registered.AccessorEdge
