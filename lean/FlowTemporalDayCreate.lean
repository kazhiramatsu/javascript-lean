import FlowTemporalDayCall

/-!
Resolve the calendar factory before reading the two lexical
constants. The field object and date are distinct fresh allocations.
Both the heap and the associated calendars extend the incoming state.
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

def construct (strict : Bool) (r : TemporalMerge.Realm) (p : Params) (opt : ObjectId)
    (e : Env) (fields : Fields) (v : DateValue) (i : ObjectId) : Plan S :=
  capture fun w a =>
    resolve strict r.root r.factory p.factory <|
    see strict e (key "calendar") (str p.system.name) <|
    see strict e (key "options") (.object opt) <|
      after (TemporalWith.newDate r p fields opt i v)
        (fun t b => At r p v t b i ∧ Extension w a t b)

theorem construct_iff :
    Pass (construct strict r p opt e fields v i) w a t b ↔
    TemporalDay.Constructed strict r p opt fields v e w a i t ∧ b = put a i p.system := by
  rw [construct,capture_iff,resolve_iff,see_iff,see_iff,after_iff,TemporalWith.newDate_iff]
  constructor
  · rintro ⟨factory,calendar,options,⟨reads,resolved,rfl⟩,fresh,kept⟩
    exact ⟨⟨factory,calendar,options,reads,resolved,fresh,kept⟩,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h.factory,h.calendar,h.options,⟨h.reads,h.resolved,rfl⟩,h.fresh,h.kept⟩

theorem create_image (ok : Pass (construct strict r p opt e fields v i) w a t b) :
    TemporalWith.fromFields r p fields w a = some (i,v,t,b) := by
  rw [construct,capture_iff,resolve_iff,see_iff,see_iff,after_iff] at ok
  exact TemporalWith.from_image ok.2.2.2.1

def line (strict : Bool) (r : TemporalMerge.Realm) (p : Params) (opt : ObjectId)
    (e : Env) (s : Statement) (f : Env) : Plan S :=
  match s with
  | .create name fields =>
    choose fun i => choose fun v =>
    after (construct strict r p opt e fields v i)
      (fun _ _ => Initialize strict e (key name) (.object i) f)
  | .test name trial =>
    choose fun i => choose fun v =>
    see strict e (key name) (.object i) <|
    see strict e (key "options") (.object opt) <|
      after (step r p i opt v trial) (fun _ _ => f = e)

theorem create_iff :
    Pass (line strict r p opt e (.create name fields) f) w a t b ↔
    ∃ i v, TemporalDay.Constructed strict r p opt fields v e w a i t ∧
      b = put a i p.system ∧ TemporalDay.Initialized (.script strict) e (key name) (.object i) f := by
  rw [line,choose_iff]
  refine exists_congr fun _ => choose_iff.trans (exists_congr fun _ => ?_)
  rw [after_iff,construct_iff,initialize_iff,and_assoc]

theorem test_iff :
    Pass (line strict r p opt e (.test name x) f) w a t b ↔
    ∃ i v, e.read (.script strict) (key name) = some (.object i) ∧
      e.read (.script strict) (key "options") = some (.object opt) ∧
      TemporalDay.Step r p v i opt w a x t b ∧ f = e := by
  rw [line,choose_iff]
  refine exists_congr fun _ => choose_iff.trans (exists_congr fun _ => ?_)
  rw [see_iff,see_iff,after_iff,step_iff]

end JsProof.Test262.TemporalDayComposition
