import FlowTemporalWrapScope

/-!
The loop form reads the current largestUnit lexical binding in each
assertion. It evaluates the rendered message after the distance result.
Both forms preserve the exact order of the invocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrapComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalWrap (Block Assertion)
variable {xs ys : List Assertion} {q : Block} {qs rs : List Block}

open TemporalDistanceComposition (invoke invoke_iff)
open TemporalWrap (unitKey cell)

def Reads (strict : Bool) (e : Env) (msg : Text) (x : Assertion) :=
  e.read (.script strict) unitKey = some (cell (x.call msg).largest) ∧
    x.text msg = x.message ++ msg ++ [41]

def single (strict loop : Bool) (r : Host) (c : Context) (e : Env) (msg : Text)
    (x : Assertion) : Plan S :=
  let call := invoke strict r c e (x.call msg) x.expected
  if loop then
    see strict e unitKey (cell (x.call msg).largest) <|
      after call fun _ _ => x.text msg = x.message ++ msg ++ [41]
  else call

theorem single_iff {loop : Bool} {x : Assertion} :
    Pass (single strict loop r c e msg x) w a t b ↔
      (loop = true → Reads strict e msg x) ∧
      TemporalDistance.Invoked strict r c e w a (x.call msg) x.expected t b := by
  cases loop
  · exact invoke_iff.trans ⟨fun h => ⟨fun no => (nomatch no),h⟩,And.right⟩
  · rw [single,ite_eq_left rfl,see_iff,after_iff,invoke_iff]
    exact ⟨fun ⟨read,run,text⟩ => ⟨fun _ => ⟨read,text⟩,run⟩,
      fun ⟨ok,run⟩ => ⟨(ok rfl).1,run,(ok rfl).2⟩⟩

def calls (strict loop : Bool) (r : Host) (c : Context) (e : Env) (msg : Text)
    (xs : List Assertion) : Plan S :=
  series (single strict loop r c e msg) xs

theorem calls_append {loop : Bool} :
    Pass (calls strict loop r c e msg (xs ++ ys)) w a t b ↔
      ∃ u l, Pass (calls strict loop r c e msg xs) w a u l ∧
        Pass (calls strict loop r c e msg ys) u l t b := series_append

theorem calls_iff {loop : Bool} :
    Pass (calls strict loop r c e msg xs) w a t b ↔
      (loop = true → TemporalWrap.Reads strict e xs msg) ∧
      TemporalWrap.Calls strict r c e msg xs w a t b := by
  induction xs generalizing w a with
  | nil =>
    rw [calls,series,skip_iff]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨fun _ _ h => (nomatch h),.done⟩
    · rintro ⟨_,h⟩; cases h; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [calls,series,seq_iff]
    constructor
    · rintro ⟨u,l,one,rest⟩
      obtain ⟨here,run⟩ := single_iff.mp one
      obtain ⟨later,tail⟩ := ih.mp rest
      refine ⟨?_,.next run tail⟩
      intro yes y mem
      cases mem with
      | head => exact here yes
      | tail _ m => exact later yes y m
    · rintro ⟨reads,h⟩
      cases h with
      | next run tail =>
        exact ⟨_,_,single_iff.mpr ⟨fun yes => reads yes _ List.mem_cons_self,run⟩,
          ih.mpr ⟨fun yes y m => reads yes y (List.mem_cons_of_mem _ m),tail⟩⟩

end JsProof.Test262.TemporalWrapComposition
