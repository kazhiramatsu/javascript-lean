import FlowTemporalWrapLoop

/-!
Each block declares local dates and then selects a single pass or
a complete unit iteration. Empty blocks and mismatched unit forms have
no passing trace. Concatenation shares the heap and outer bindings.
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

def body (strict : Bool) (r : Host) (c : Context) (e : Env) (q : Block) : Plan S :=
  before (fun _ _ => q.assertions.isEmpty = false) <|
  before (fun _ _ => ∀ x ∈ q.assertions, x.unit.isNone = q.loop) <|
    if q.loop then repeated strict r c e q.assertions else calls strict false r c e [] q.assertions

theorem body_iff :
    Pass (body strict r c e q) w a t b ↔ q.assertions.isEmpty = false ∧
      (∀ x ∈ q.assertions, x.unit.isNone = q.loop) ∧
      if q.loop then TemporalWrap.Repeated strict r c e q.assertions w a t b
      else TemporalWrap.Calls strict r c e [] q.assertions w a t b := by
  rw [body,before_iff,before_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  cases q.loop
  · exact calls_iff.trans ⟨And.right,fun ran => ⟨fun h => (nomatch h),ran⟩⟩
  · exact repeated_iff

def complete (strict : Bool) (r : Host) (c : Context) (e : Env) (q : Block) : Plan S :=
  choose fun f => seq (declare strict r c e q.locals f) (body strict r c f q)

theorem complete_iff :
    Pass (complete strict r c e q) w a t b ↔ TemporalWrap.Completed strict r c e q w a t b := by
  rw [complete,choose_iff]
  exact exists_congr fun _ => seq_iff.trans <| exists_congr fun _ =>
    exists_congr fun _ => and_congr declared_iff body_iff

def blocks (strict : Bool) (r : Host) (c : Context) (e : Env) (qs : List Block) : Plan S :=
  series (complete strict r c e) qs

theorem blocks_append :
    Pass (blocks strict r c e (qs ++ rs)) w a t b ↔
      ∃ u l, Pass (blocks strict r c e qs) w a u l ∧
        Pass (blocks strict r c e rs) u l t b := series_append

theorem blocks_iff :
    Pass (blocks strict r c e qs) w a t b ↔ TemporalWrap.Runs strict r c e qs w a t b := by
  induction qs generalizing w a with
  | nil =>
    rw [blocks,series,skip_iff]
    exact ⟨fun ⟨x,y⟩ => by cases x; cases y; exact .done,fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | cons q qs ih =>
    rw [blocks,series,seq_iff]
    constructor
    · rintro ⟨u,l,first,rest⟩
      exact .next (complete_iff.mp first) (ih.mp rest)
    · intro h
      cases h with
      | next first rest => exact ⟨_,_,complete_iff.mpr first,ih.mpr rest⟩

end JsProof.Test262.TemporalWrapComposition
