import Test262TemporalRecordProgram

/-!
Allocate a fresh argument per iteration. Successful calls, including
both directions of a comparison, share that argument. A subsequent
calendar write occurs only after all successful assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {w u z : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
variable {helpers strict : Bool} {p : Program}
open TemporalInfinity (Along Sequence)
open TemporalTypes (Made)

def Body (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (i fn : ObjectId)
    (id : Text) (w z : World S) :=
  ∃ j u y, Made r w (withCalendar id p.fields) j u ∧
    Sequence (Call strict r p.site p.binding i j fn p.fields id) p.steps u y ∧
    Retest strict r e p.site p.binding i j y z p.change

theorem body (strict : Bool) (live : Global r e p.site w) (ctx : Bound r w p.site p.binding i)
    (clean : Clean r w) (printer : Printable w r fn)
    (ok : Checked helpers p val) (known : CalendarId.Recognized id) :
    ∃ z, Body strict r e p i fn id w z ∧ w.extendsHeap z := by
  obtain ⟨j,u,built,store,wu⟩ := TemporalTypes.made r w (withCalendar id p.fields)
  have each : Along (Call strict r p.site p.binding i j fn p.fields id) p.steps u := by
    intro step mem t ut
    have wt := World.append wu ut
    obtain ⟨_,h⟩ := ok.passed step mem
    exact invokeStep strict (live.preserved wt) (ctx.preserved wt)
      (store.preserved ut) (clean.preserved wt) (printer.later wt) known ok.valid h
  obtain ⟨y,seq,uy⟩ := TemporalInfinity.sequenceAt each 0
  obtain ⟨z,change,wz⟩ := retest strict live ctx clean built.1 (World.append wu uy)
    (store.preserved uy) p.change ok.after
  exact ⟨z,⟨j,u,y,built,seq,change⟩,wz⟩

def text (x : Text) : V := .primitive (.text x)

theorem original {xs : List Text} {v : V} (member : v ∈ xs.map text) :
    ∃ x, x ∈ xs ∧ text x = v := by
  induction xs with
  | nil => cases member
  | cons x xs ih =>
    cases member with
    | head => exact ⟨x,.head _,rfl⟩
    | tail _ mem =>
      obtain ⟨y,part,eq⟩ := ih mem
      exact ⟨y,.tail _ part,eq⟩

def Item (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (i fn : ObjectId)
    (v : V) (w z : World S) :=
  ∃ id, v = text id ∧ Body strict r e p i fn id w z

inductive Iterations (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (i fn : ObjectId)
    (w : World S) : Inputs → World S → Prop where
  | once {x : Text} {z : World S} : Body strict r e p i fn x w z →
      Iterations strict r e p i fn w (.once x) z
  | loop {xs : List Text} {a : ObjectId} {u z : World S} :
      TemporalTypes.Literal r w (xs.map text) a u →
      TemporalTypes.Walk (Item strict r e p i fn) a xs.length u 0 (xs.map text) z →
      Iterations strict r e p i fn w (.loop xs) z

theorem iterate (strict : Bool) (live : Global r e p.site w) (ctx : Bound r w p.site p.binding i)
    (clean : Clean r w) (printer : Printable w r fn) (ok : Checked helpers p val) :
    ∃ z, Iterations strict r e p i fn w p.inputs z ∧ w.extendsHeap z := by
  have small := ok.small
  have ids := ok.calendar
  cases hit : p.inputs with
  | once x =>
    rw [hit] at ids
    obtain ⟨_,run,wz⟩ := body strict live ctx clean printer ok (ids x (.head _))
    exact ⟨_,.once run,wz⟩
  | loop xs =>
    rw [hit] at small ids
    have bound : (xs.map text).length ≤ Arrays.maxLength := by rw [List.length_map]; exact small
    obtain ⟨a,u,arr,avail,wu⟩ := TemporalTypes.literal r w bound
    rw [List.length_map] at avail
    have each : Along (Item strict r e p i fn) (xs.map text) u := by
      intro value mem y uy
      obtain ⟨x,m,rfl⟩ := original mem
      have wy := World.append wu uy
      obtain ⟨z,run,yz⟩ := body strict (live.preserved wy) (ctx.preserved wy)
        (clean.preserved wy) (printer.later wy) ok (ids _ m)
      exact ⟨z,⟨x,rfl,run⟩,yz⟩
    obtain ⟨_,steps,uz⟩ := TemporalWrong.walk each avail
    exact ⟨_,.loop arr steps,World.append wu uz⟩

end JsProof.Test262.TemporalRecord
