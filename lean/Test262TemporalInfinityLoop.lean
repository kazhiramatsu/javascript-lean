import Test262TemporalInfinityCall

/-!
Use one length snapshot per forEach. Its literal arrays are dense.
A present data property witnesses HasProperty and Get at each index.
No array is created for a single named field or an omitted option.
Those paths and straight-line assertions use the same sequencing law.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalInfinity
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Live Ready)
open TemporalTypes (Part Bag Clean)
open GeneratorMeta (V key ascii)
open Values (Text Number)

variable {S : Type} {r : Realm} {w t : World S} {i : ObjectId} {k : Part} {xs : Bag}
  {v : V} {ks : List Part}
  {p : Program} {j : ObjectId} {sym : SymbolId} {u : World S} {sign : Sign}
  {a : Trial} {opt : Option Text} {strict : Bool}
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

abbrev Step (S α : Type) := α → World S → World S → Prop

inductive Series {α : Type} (step : Step S α) (access : World S → Nat → α → Prop) :
    World S → Nat → List α → World S → Prop where
  | done {start pos} : Series step access start pos [] start
  | next {start mid stop pos x xs} :
      access start pos x → step x start mid → Series step access mid (pos+1) xs stop →
      Series step access start pos (x::xs) stop

variable {α : Type} {xs' : List α} {step : Step S α} {a' n pos : Nat} {view : α → V}

def Along (step : Step S α) (xs : List α) (w : World S) :=
  ∀ x, x ∈ xs → ∀ z, w.extendsHeap z → ∃ t, step x z t ∧ z.extendsHeap t

theorem Along.later (h : Along step xs' w) (e : w.extendsHeap t) : Along step xs' t :=
  fun x mem z later => h x mem z (World.append e later)

theorem Along.tail {x : α} (h : Along step (x::xs') w) : Along step xs' w :=
  fun y mem => h y (.tail _ mem)

def Sequence (step : Step S α) (xs : List α) (w t : World S) :=
  Series step (fun _ _ _ => True) w 0 xs t

theorem sequenceAt (h : Along step xs' w) (p : Nat) :
    ∃ t, Series step (fun _ _ _ => True) w p xs' t ∧ w.extendsHeap t := by
  induction xs' generalizing w p with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons x xs ih =>
    obtain ⟨u,first,wu⟩ := h x (.head _) _ (World.unchanged _)
    obtain ⟨t,rest,ut⟩ := ih (h.tail.later wu) (p+1)
    exact ⟨_,.next trivial first rest,World.append wu ut⟩

def element (view : α → V) (a n : Nat) (w : World S) (pos : Nat) (x : α) :=
  pos < n ∧ Reads w.heap a (indexKey pos) (view x)

theorem elements (h : Along step xs' w)
    (items : TemporalTypes.Available w a' n pos (xs'.map view)) :
    ∃ t, Series step (element view a' n) w pos xs' t ∧ w.extendsHeap t := by
  induction xs' generalizing w pos with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.map_cons] at items
    have lt : pos < n := by
      have eq : pos + ((xs.map view).length + 1) = n := items.1
      rw [← eq,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    have get := (items.2 _ (World.unchanged _)).2 0 (view x) rfl
    obtain ⟨u,first,wu⟩ := h x (.head _) _ (World.unchanged _)
    obtain ⟨t,rest,ut⟩ := ih (h.tail.later wu) (items.next wu)
    exact ⟨_,.next ⟨lt,get⟩ first rest,World.append wu ut⟩

def ForEach (r : Realm) (view : α → V) (step : Step S α) (xs : List α) (w t : World S) :=
  ∃ a u, TemporalTypes.Literal r w (xs.map view) a u ∧
    Reads u.heap a lengthKey (.primitive (.number (.ofNat xs.length))) ∧
    Series step (element view a xs.length) u 0 xs t

def Loop (r : Realm) (array : Bool) (view : α → V) (step : Step S α)
    (xs : List α) (w t : World S) :=
  if array then ForEach r view step xs w t else Sequence step xs w t

theorem loop (r : Realm) (array : Bool) (view : α → V) (h : Along step xs' w)
    (small : xs'.length ≤ Arrays.maxLength) :
    ∃ t, Loop r array view step xs' w t ∧ w.extendsHeap t := by
  cases array with
  | false => exact sequenceAt h 0
  | true =>
    have len : (xs'.map view).length ≤ Arrays.maxLength := by rw [List.length_map]; exact small
    obtain ⟨a,u,created,items,wu⟩ := TemporalTypes.literal r w len
    rw [List.length_map] at items
    obtain ⟨t,steps,ut⟩ := elements (h.later wu) items
    exact ⟨_,⟨a,u,created,(items.2 _ (World.unchanged _)).1,steps⟩,World.append wu ut⟩

end JsProof.Test262.TemporalInfinity
