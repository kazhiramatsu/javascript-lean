import Test262TemporalCalendarEvaluate

/-!
Materialize nested arrays from left to right. Keep both identities
for each row. The element read by the outer loop need not be the
calendar value bound by destructuring.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalCalendar
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {r : Realm} {w u t : World S} {x : V}
  {field : Bool} {f : Fault} {i : ObjectId} {a : Sample} {env : CalendarId.Host}

structure Cell where
  row : Row
  element : V
  value : V

inductive Evaluate (r : Realm) : World S → List Row → List Cell → World S → Prop where
  | empty {w : World S} : Evaluate r w [] [] w
  | cons {w u z t : World S} {row : Row} {rows : List Row} {v x : V} {xs : List Cell} :
      Make r w row.sample v u → Wrap r u v row.label x z → Evaluate r z rows xs t →
      Evaluate r w (row::rows) (⟨row,x,v⟩::xs) t

variable {rows : List Row} {xs : List Cell} {c : Cell}

def Readable (w : World S) (c : Cell) :=
  Open w c.value c.row.label c.element

structure Sound (env : CalendarId.Host) (field : Bool) (f : Fault) (w : World S) (c : Cell) : Prop where
  bound : Readable w c
  error : Failure env w field c.value f

theorem evaluate (r : Realm) (w : World S) (env : CalendarId.Host)
    (ok : ∀ row, row ∈ rows → accepts field f row.sample = true) :
    ∃ xs t, Evaluate r w rows xs t ∧ xs.length = rows.length ∧ w.extendsHeap t ∧
      ∀ c, c ∈ xs → ∀ u, t.extendsHeap u → Sound env field f u c := by
  induction rows generalizing w with
  | nil => exact ⟨_,_,.empty,rfl,World.unchanged _,fun _ h => by cases h⟩
  | cons row rows ih =>
    obtain ⟨v,u,first,wu⟩ := make r w row.sample
    obtain ⟨x,z,pair,reads,uz⟩ := wrap r u v row.label
    obtain ⟨xs,t,rest,size,zt,good⟩ := ih z (fun c h => ok c (.tail _ h))
    refine ⟨_,_,.cons first pair rest,congrArg Nat.succ size,World.append wu (World.append uz zt),?_⟩
    intro c mem y ty
    cases mem with
    | head =>
      have e := World.append zt ty
      exact ⟨reads _ e,(first.failure (ok row (.head _)) env).preserved (World.append uz e)⟩
    | tail _ sub => exact good c sub y ty

def Built (r : Realm) (w : World S) (rows : List Row) (xs : List Cell) (a : ObjectId) (t : World S) :=
  ∃ u, Evaluate r w rows xs u ∧ TemporalTypes.Literal r u (xs.map Cell.element) a t

def Available (w : World S) (a : ObjectId) (xs : List Cell) :=
  TemporalTypes.Available w a xs.length 0 (xs.map Cell.element)

def Valid (env : CalendarId.Host) (field : Bool) (f : Fault) (w : World S) (xs : List Cell) :=
  ∀ c, c ∈ xs → ∀ u, w.extendsHeap u → Sound env field f u c

theorem build (r : Realm) (env : CalendarId.Host) (w : World S)
    (small : rows.length ≤ Arrays.maxLength)
    (ok : ∀ row, row ∈ rows → accepts field f row.sample = true) :
    ∃ xs a t, Built r w rows xs a t ∧ Available t a xs ∧
      Valid env field f t xs ∧ w.extendsHeap t := by
  obtain ⟨xs,u,run,size,wu,good⟩ := evaluate r w env ok
  have bound : (xs.map Cell.element).length ≤ Arrays.maxLength := by
    rw [List.length_map,size]; exact small
  obtain ⟨a,t,arr,reads,ut⟩ := TemporalTypes.literal r u bound
  rw [List.length_map] at reads
  exact ⟨xs,a,t,⟨_,run,arr⟩,reads,fun c h z e => good c h z (World.append ut e),World.append wu ut⟩

end JsProof.Test262.TemporalCalendar
