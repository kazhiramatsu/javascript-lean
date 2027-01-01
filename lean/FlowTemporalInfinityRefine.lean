import FlowTemporalInfinityTrial
import FlowTemporalTablesChoice

/-!
Lift pointwise refinement through every loop layer. In addition to
preserving the original relation at the same states, the strengthened
relation preserves all old nodes, their payloads and the symbol supply.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

variable {X : Type} {xs : List X} {precise original : Step S X} {pos : Nat}
  {seen : World S → Nat → X → Prop} {view : X → V} {onArray : Bool}

def Refines (precise original : Step S X) : Prop :=
  ∀ {x w t}, precise x w t → original x w t ∧ w.extendsHeap t ∧ t.symbol = w.symbol

theorem refines_series (rule : Refines precise original) (run : Series precise seen w pos xs t) :
    Series original seen w pos xs t ∧ w.extendsHeap t ∧ t.symbol = w.symbol := by
  induction run with
  | done => exact ⟨.done,World.unchanged _,rfl⟩
  | next read ran _ ih =>
    obtain ⟨h,keep,sym⟩ := rule ran
    exact ⟨.next read h ih.1,World.append keep ih.2.1,ih.2.2.trans sym⟩

theorem refines_each (rule : Refines precise original) (run : ForEach r view precise xs w t) :
    ForEach r view original xs w t ∧ w.extendsHeap t ∧ t.symbol = w.symbol := by
  obtain ⟨id,u,literal,length,loop⟩ := run
  obtain ⟨old,later,sym⟩ := refines_series rule loop
  refine ⟨⟨id,u,literal,length,old⟩,World.append (TemporalTypesComposition.array_keeps literal) later,?_⟩
  obtain ⟨_,_,_,rfl⟩ := literal
  exact sym

theorem refines_choice (rule : Refines precise original) (run : Loop r onArray view precise xs w t) :
    Loop r onArray view original xs w t ∧ w.extendsHeap t ∧ t.symbol = w.symbol := by
  cases onArray
  · exact refines_series rule run
  · exact refines_each rule run

theorem refines_trial : Refines (S := S) (Precise strict r sym p i j k sign opt)
    (Attempt strict r sym p i j k sign opt) :=
  fun {_ _ _} h => ⟨erase_trial h,trial_state h⟩

theorem restore_trial (live : Live r p.site w) (raw : Attempt strict r sym p i j k sign opt a w t) :
    ∃ u, Precise strict r sym p i j k sign opt a w u ∧ w.extendsHeap u := by
  obtain ⟨_,_,y,_,_,_,_,h⟩ := raw
  obtain ⟨uy,wy,_⟩ := reached_state (reached_of_call h)
  have result := (numeric (sys := TemporalWorld.system) h.probe uy).2
  have wd := World.append wy (after_preserves y a.observed).1
  obtain ⟨_,caught,dt⟩ := TemporalInvalid.caught (live.preserved wd)
  exact ⟨_,⟨_,_,_,_,_,_,h.probe,h.resolves,h.callable,h.member,h.evaluates,h.enters,
    h.first,h.reads,result,abrupt _ _ _,caught⟩,World.append wd dt⟩

end JsProof.Test262.TemporalInfinityComposition
