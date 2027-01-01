import FlowTemporalPairDifference

/-!
Resolve the method before the argument read. In the weeks path,
the options allocation precedes entry but its fields are read only
after copying the second date. The no-options path creates no bag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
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
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalPair (Marked Returned rest delta)
open TemporalDistance (method)
variable {one two : Key}

def returned (strict : Bool) (r : Host) (c : Context) (v z : DateValue) (tag : Option Civil.System)
    (i j : ObjectId) (week : Bool) (id : ObjectId) (e : Env) (one two : Key) : Plan S :=
  see strict e one (.object i) <|
  before (fun w a => Marked r c v tag w a i) <|
  probe i (key (method c.sub)) (.object (r.member c.sub)) <|
  resolve strict r.root (r.member c.sub) (.method c.p.kind.family.name true (method c.sub)) <|
  before (fun _ _ => r.calls (r.member c.sub) = true) <|
  see strict e two (.object j) <|
  before (fun w a => Marked r c z tag w a j) <|
  capture fun w _ =>
    seq (arguments r week) <|
    before (fun m _ =>
      let args := .object j :: rest w week
      ∀ cont : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
        enter m.slots (.require c.p.kind.family) (.object i) args m.heap cont = cont i args m.heap) <|
      after (calculate r c v z tag i w week id) fun t _ => seen r (delta c week v z) id t

theorem returned_iff :
    Pass (returned strict r c v z tag i j week id e one two) w a t b ↔
      e.read (.script strict) one = some (.object i) ∧
      e.read (.script strict) two = some (.object j) ∧
      Returned strict r c v z tag i j w a week id t b := by
  rw [returned,see_iff,before_iff,probe_iff,resolve_iff,before_iff,see_iff,before_iff,
    capture_iff,seq_iff]
  constructor
  · rintro ⟨lhs,left,lookup,resolved,fn,rhs,right,m,l,op,more⟩
    obtain ⟨req,rfl,rfl⟩ := arguments_iff.mp op
    rw [before_iff,after_iff,calculate_iff,seen_iff] at more
    obtain ⟨entry,math,endstep⟩ := more
    exact ⟨lhs,rhs,left,right,lookup,resolved,fn,req,entry,math,endstep⟩
  · rintro ⟨lhs,rhs,⟨left,right,lookup,resolved,fn,req,entry,math,endstep⟩⟩
    exact ⟨lhs,left,lookup,resolved,fn,rhs,right,_,_,
      arguments_iff.mpr ⟨req,rfl,rfl⟩,before_iff.mpr ⟨entry,
        after_iff.mpr ⟨calculate_iff.mpr math,seen_iff.mpr endstep⟩⟩⟩

end JsProof.Test262.TemporalPairComposition
