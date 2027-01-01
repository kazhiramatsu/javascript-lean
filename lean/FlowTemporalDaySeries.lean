import FlowTemporalDayCreate
import FlowTemporalWithSeries

/-!
Each step preserves its specific lexical environment and calendar
updates. The composition theorem splits the original relation at
arbitrary statement boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalDay (Dates Statement Trial Extension)
variable {d : Dates} {ctx : TemporalDay.Program} {x : Trial} {xs ys : List Statement}
  {name : String}

def steps (strict : Bool) (r : TemporalMerge.Realm) (p : Params) (opt : ObjectId)
    (e : Env) (xs : List Statement) (f : Env) : Plan S :=
  TemporalWith.statements (line strict r p opt) e xs f

theorem steps_iff :
    Pass (steps strict r p opt e xs f) w a t b ↔
      TemporalDay.Executes strict r p opt e w a xs f t b := by
  induction xs generalizing w a e with
  | nil =>
    rw [steps,TemporalWith.statements,check_iff]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩; exact .done
    · intro ok; cases ok; exact ⟨rfl,rfl,rfl⟩
  | cons s xs ih =>
    rw [steps,TemporalWith.statements,choose_iff]
    constructor
    · rintro ⟨g,ok⟩
      obtain ⟨u,l,one,more⟩ := seq_iff.mp ok
      cases s with
      | create name fields =>
        obtain ⟨_,_,make,rfl,init⟩ := create_iff.mp one
        exact .create make init (ih.mp more)
      | test name trial =>
        obtain ⟨_,_,read,policy,call,rfl⟩ := test_iff.mp one
        exact .test read policy call (ih.mp more)
    · intro h
      cases h with
      | create make init tail =>
        exact ⟨_,seq_iff.mpr ⟨_,_,create_iff.mpr ⟨_,_,make,rfl,init⟩,ih.mpr tail⟩⟩
      | test read policy call tail =>
        exact ⟨_,seq_iff.mpr ⟨_,_,test_iff.mpr ⟨_,_,read,policy,call,rfl⟩,ih.mpr tail⟩⟩

theorem steps_append :
    Pass (steps strict r p opt e (xs ++ ys) f) w a t b ↔
      ∃ g m l, Pass (steps strict r p opt e xs g) w a m l ∧
        Pass (steps strict r p opt g ys f) m l t b :=
  TemporalWith.statements_append

theorem executes_append :
    TemporalDay.Executes strict r p opt e w a (xs ++ ys) f t b ↔
      ∃ g m l, TemporalDay.Executes strict r p opt e w a xs g m l ∧
        TemporalDay.Executes strict r p opt g m l ys f t b :=
  steps_iff.symm.trans (steps_append.trans (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr steps_iff steps_iff))

end JsProof.Test262.TemporalDayComposition
