import Test262TemporalRoundRow

/-!
Build the dense input to forEach before any callback runs.
Each row carries its own object identity and a stable description
of its visible entries. Rows may themselves contain arrays.
The fragment has no observer of a partially constructed array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalRound
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean Visible fieldKey)
open TemporalConstruct (Input Literal)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

variable {S : Type} {w v z : World S} {r : Realm} {i j : ObjectId} {f : Family}
  {m : Mode} {u : Objects.Temporal.Options.Measure} {strict : Bool}
open TemporalInfinity (Step Along ForEach)
open TemporalTypes (Available)
variable {α : Type}

abbrev Write (S α : Type) := α → World S → V → World S → Prop
abbrev ShowRow (S α : Type) := World S → α → V → Prop

inductive Rows (make : Write S α) :
    World S → List α → List (α × V) → World S → Prop where
  | nil {w : World S} : Rows make w [] [] w
  | cons {w t z : World S} {x xs y rest} : make x w y t → Rows make t xs rest z →
      Rows make w (x::xs) ((x,y)::rest) z

variable {make : Write S α} {view : ShowRow S α}
  {xs : List α} {pairs : List (α × V)} {step : Step S α}

theorem Rows.length (built : Rows make w xs pairs z) : pairs.length = xs.length := by
  induction built with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Rows.source (built : Rows make w xs pairs z) (entry : α × V) (mem : entry ∈ pairs) :
    entry.1 ∈ xs := by
  induction built with
  | nil => cases mem
  | cons _ _ ih =>
    cases mem with
    | head => exact .head _
    | tail _ later => exact .tail _ (ih later)

def Prepare (make : Write S α) (view : ShowRow S α) (xs : List α) :=
  ∀ x, x ∈ xs → ∀ w, ∃ y t, make x w y t ∧ w.extendsHeap t ∧
    ∀ z, t.extendsHeap z → view z x y

theorem pack (w : World S) (ok : Prepare make view xs) :
    ∃ pairs z, Rows make w xs pairs z ∧ w.extendsHeap z ∧
      ∀ entry, entry ∈ pairs → ∀ t, z.extendsHeap t → view t entry.1 entry.2 := by
  induction xs generalizing w with
  | nil =>
    refine ⟨_,_,.nil,World.unchanged w,?_⟩
    intro entry mem;cases mem
  | cons x xs ih =>
    obtain ⟨y,v,makeOne,wv,showOne⟩ := ok x (.head _) w
    obtain ⟨pairs,z,made,vz,rest⟩ := ih v (fun a h => ok a (.tail _ h))
    refine ⟨_,_,.cons makeOne made,World.append wv vz,?_⟩
    intro entry mem t zt
    cases mem with
    | head => exact showOne t (World.append vz zt)
    | tail _ later => exact rest _ later t zt

def Dispatch (view : ShowRow S α) (step : Step S α) (entry : α × V) (w z : World S) :=
  view w entry.1 entry.2 ∧ step entry.1 w z

def Table (r : Realm) (make : Write S α) (view : ShowRow S α) (step : Step S α)
    (xs : List α) (w z : World S) :=
  ∃ pairs t, Rows make w xs pairs t ∧ ForEach r Prod.snd (Dispatch view step) pairs t z

theorem table (r : Realm) (build : Prepare make view xs) (each : Along step xs w)
    (small : xs.length ≤ Arrays.maxLength) :
    ∃ z, Table r make view step xs w z ∧ w.extendsHeap z := by
  obtain ⟨pairs,t,made,wt,showRows⟩ := pack w build
  have along : Along (Dispatch view step) pairs t := by
    intro entry mem u tu
    obtain ⟨z,ran,uz⟩ := each _ (made.source entry mem) u (World.append wt tu)
    exact ⟨z,⟨showRows entry mem u tu,ran⟩,uz⟩
  have len := made.length
  obtain ⟨z,run,tz⟩ := TemporalInfinity.loop r true Prod.snd along (len ▸ small)
  exact ⟨z,⟨pairs,t,made,run⟩,World.append wt tz⟩

end JsProof.Test262.TemporalRound
