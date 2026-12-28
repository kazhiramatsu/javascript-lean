import Test262TemporalZoneWrongCall

/-!
Allocate all pair arrays before entering either loop. The for-of
iterator reads the live outer length even on its terminal step.
The binding pattern reads indices zero and one on the nested array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneWrong
open Objects Objects.Temporal
open Values (Text Datum)
open GeneratorMeta (V ascii)
open TemporalCalendar (Row Cell Make Sample Wrong)
open TemporalZone (Realm Aux)
open TemporalTypes (TypeErrorInfo Fault errors)

open TemporalCalendar (Evaluate Built Available Readable)
variable {S : Type} {w t : World S} {k : Now.Kind} {te : TypeErrorInfo} {r : Realm} {e : Aux}
  {d : Bool} {rows : List Row}

def valid (d : Bool) (row : Row) := row.label.isSome && accepts d row.sample

def Prepared (d : Bool) (w : World S) (c : Cell) :=
  c.row.label.isSome = true ∧ Readable w c ∧ Bad w d c.value

theorem evaluate (e : Aux) (w : World S) (ok : rows.all (valid d) = true) :
    ∃ xs t, Evaluate e w rows xs t ∧ xs.length = rows.length ∧ w.extendsHeap t ∧
      ∀ c, c ∈ xs → ∀ u, t.extendsHeap u → Prepared d u c := by
  induction rows generalizing w with
  | nil => exact ⟨_,_,.empty,rfl,World.unchanged _,fun _ h => by cases h⟩
  | cons row rows ih =>
    rw [List.all_cons,Bool.and_eq_true,valid,Bool.and_eq_true] at ok
    obtain ⟨v,u,first,wu⟩ := TemporalCalendar.make e w row.sample
    obtain ⟨x,z,pair,reads,uz⟩ := TemporalCalendar.wrap e u v row.label
    obtain ⟨xs,t,rest,size,zt,good⟩ := ih z ok.2
    refine ⟨_,_,.cons first pair rest,congrArg Nat.succ size,World.append wu (World.append uz zt),?_⟩
    intro c mem y ty
    cases mem with
    | head =>
      have ext := World.append zt ty
      exact ⟨ok.1.1,reads _ ext,(rejected first ok.1.2).later (World.append uz ext)⟩
    | tail _ sub => exact good c sub y ty

def checkRows (d : Bool) (xs : List Row) :=
  decide (0 < xs.length ∧ xs.length ≤ Arrays.maxLength) && xs.all (valid d)

def Body (s : Bool) (r : Realm) (e : Aux) (te : TypeErrorInfo) (k : Now.Kind)
    (d : Bool) (c : Cell) (w t : World S) :=
  c.row.label.isSome = true ∧ Readable w c ∧ Call s r e te k d c.value w t

def Loop (s : Bool) (r : Realm) (e : Aux) (te : TypeErrorInfo) (k : Now.Kind)
    (d : Bool) (rows : List Row) (w t : World S) :=
  ∃ xs a u, Built e w rows xs a u ∧
    TemporalCalendar.Walk true (Body s r e te k d) a xs.length u 0 xs t

theorem loop (s : Bool) (live : Live r e te k w) (ok : checkRows d rows = true) :
    ∃ t, Loop s r e te k d rows w t ∧ w.extendsHeap t := by
  rw [checkRows,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨xs,u,run,size,wu,good⟩ := evaluate e w ok.2
  have bound : (xs.map Cell.element).length ≤ Arrays.maxLength := by
    rw [List.length_map,size]; exact ok.1.2
  obtain ⟨a,z,arr,reads,uz⟩ := TemporalTypes.literal e u bound
  rw [List.length_map] at reads
  have wz := World.append wu uz
  have usable : TemporalInfinity.Along (Body s r e te k d) xs z := by
    intro c mem y ext
    obtain ⟨someLabel,opened,bad⟩ := good c mem y (World.append uz ext)
    obtain ⟨t,attempt,pres⟩ := call s (live.later (World.append wz ext)) bad
    exact ⟨_,⟨someLabel,opened,attempt⟩,pres⟩
  obtain ⟨t,steps,zt⟩ := TemporalCalendar.walk true usable reads
  exact ⟨_,⟨xs,a,z,⟨_,run,arr⟩,steps⟩,World.append wz zt⟩

end JsProof.Test262.TemporalZoneWrong
