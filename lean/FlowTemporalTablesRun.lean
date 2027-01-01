import FlowTemporalTablesLoop

/-!
Allocate the complete table before the first callback. The callback
checks visibility on the current heap. Heap extension composes across
row creation, outer array construction, and the whole callback series.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTables
open Objects Objects.Temporal TemporalWorld
open GeneratorMeta (V)
open Assign (lengthKey indexKey)
open Flow (Runs)
open TemporalTypesComposition (array array_iff array_keeps)
variable {S X : Type} {w v t z : World S} {r : TemporalInvalid.Realm}
  {sys : Machine S} {i n pos : Nat} {item : X} {val : V}
  {xs ys : List X} {entries : List (X × V)}
  {make : TemporalRound.Write S X} {view : TemporalRound.ShowRow S X}
  {step : TemporalInfinity.Step S X} {values : X → V}
  {build : X → Code S V} {check : X → V → Code S Unit} {body : X → Code S Unit}

open TemporalRound (Dispatch Table)

def Sees (check : X → V → Code S Unit) (view : TemporalRound.ShowRow S X) : Prop :=
  ∀ {sys : Machine S} {item : X} {val : V} {w t : World S},
    Runs sys (check item val) w () t ↔ view w item val ∧ w = t

def callback (check : X → V → Code S Unit) (body : X → Code S Unit)
    (entry : X × V) : Code S Unit :=
  seq (check entry.1 entry.2) (body entry.1)

theorem callback_iff (seen : Sees check view) (call : Implements body step) :
    Implements (callback check body) (Dispatch view step) := by
  intro sys item w t
  rw [callback,seq_iff,Dispatch]
  constructor
  · rintro ⟨_,read,act⟩
    obtain ⟨ok,rfl⟩ := seen.mp read
    exact ⟨ok,call.mp act⟩
  · exact fun ⟨ok,act⟩ => ⟨_,seen.mpr ⟨ok,rfl⟩,call.mpr act⟩

def compile (r : TemporalInvalid.Realm) (build : X → Code S V) (check : X → V → Code S Unit)
    (body : X → Code S Unit) (xs : List X) : Code S Unit :=
  (rows build xs).bind fun pairs => each r Prod.snd (callback check body) pairs

theorem table_iff (made : Makes build make) (seen : Sees check view)
    (call : Implements body step) :
    Runs sys (compile r build check body xs) w () z ↔ Table r make view step xs w z := by
  rw [compile,Runs.bind_iff,Table]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr (rows_iff made) (each_iff (callback_iff seen call))

theorem rows_preserve (written : ∀ {x w val t}, make x w val t → w.extendsHeap t)
    (built : TemporalRound.Rows make w xs entries t) : w.extendsHeap t := by
  induction built with
  | nil => exact World.unchanged _
  | cons head _ ih => exact World.append (written head) ih

theorem series_preserves {access : World S → Nat → X × V → Prop}
    (keep : ∀ {x w t}, step x w t → w.extendsHeap t)
    (series : TemporalInfinity.Series (Dispatch view step) access w pos entries t) :
    w.extendsHeap t := by
  induction series with
  | done => exact World.unchanged _
  | next _ applied _ ih => exact World.append (keep applied.2) ih

theorem preserves (written : ∀ {x w val t}, make x w val t → w.extendsHeap t)
    (keep : ∀ {x w t}, step x w t → w.extendsHeap t)
    (exec : Table r make view step xs w z) : w.extendsHeap z := by
  obtain ⟨pairs,t,built,_,_,created,_,series⟩ := exec
  exact World.append (rows_preserve written built)
    (World.append (array_keeps created) (series_preserves keep series))

end JsProof.Test262.TemporalTables
