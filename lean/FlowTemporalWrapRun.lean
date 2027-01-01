import FlowTemporalWrapJourney

/-!
A complete script has concrete declaration and block traces, and
a final state retaining the initial outer bindings. The deterministic
representative returns exactly this environment, world and slot map.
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

open TemporalWrap (initial header)
open TemporalDay (Extension)
variable {p : Bool × List Block}

def run (strict : Bool) (c : Context) (p : Bool × List Block) (r : Host) (target : Object) :
    Plan S :=
  capture fun w a =>
    choose fun e =>
      after (seq (prelude strict p.1 r c target e) (blocks strict r c e p.2)) fun t b =>
        Extension w a t b ∧ TemporalMove.State r.prior c (initial p.1) e t b

def Executed (strict : Bool) (c : Context) (p : Bool × List Block) (r : Host)
    (target : Object) (w : World S) (a : Calendars) (t : World S) (b : Calendars) :=
  ∃ e u l, TemporalWrap.Prelude strict p.1 r c target w a e u l ∧
    TemporalWrap.Runs strict r c e p.2 u l t b ∧ Extension w a t b ∧
    TemporalMove.State r.prior c (initial p.1) e t b

theorem execution_iff :
    Pass (run strict c p r target) w a t b ↔ Executed strict c p r target w a t b := by
  rw [run,capture_iff,choose_iff]
  constructor
  · rintro ⟨e,first⟩
    obtain ⟨steps,kept⟩ := after_iff.mp first
    obtain ⟨u,l,decl,ran⟩ := seq_iff.mp steps
    exact ⟨e,u,l,prelude_iff.mp decl,blocks_iff.mp ran,kept⟩
  · rintro ⟨e,u,l,decl,ran,kept⟩
    exact ⟨e,after_iff.mpr ⟨seq_iff.mpr ⟨u,l,prelude_iff.mpr decl,blocks_iff.mpr ran⟩,kept⟩⟩

theorem realized_iff :
    (∃ t b, Pass (run strict c p r target) w a t b) ↔ TemporalWrap.Realized strict c p r w a target := by
  constructor
  · rintro ⟨t,b,h⟩
    obtain ⟨e,u,l,ran⟩ := execution_iff.mp h
    exact ⟨e,u,l,t,b,ran⟩
  · rintro ⟨e,u,l,t,b,ran⟩
    exact ⟨t,b,execution_iff.mpr ⟨e,u,l,ran⟩⟩

def canonical (strict : Bool) (r : Host) (c : Context) (p : Bool × List Block)
    (target : Object) (w : World S) (a : Calendars) :
    Option (TemporalDistanceComposition.Image S) := do
  let (e,u,l) ← scopeImage strict r c {} ⟨target,[]⟩ w a (header p.1)
  let (t,b) ← executeAll strict p.1 r c e p.2 u l
  return (e,t,b)

theorem canonical_result (strict : Bool) (ready : TemporalMatrix.Ready r c.p w)
    (target : Object) (a : Calendars) (ok : p.2.all (Block.check c p.1)) :
    ∃ e t b, canonical strict r c p target w a = some (e,t,b) ∧
      Pass (run strict c p r target) w a t b ∧ TemporalMove.State r.prior c (initial p.1) e t b ∧
      Executed strict c p r target w a t b := by
  obtain ⟨e,u,l,image,decl,ex,post,root⟩ := prelude_exact strict p.1 ready target a
  obtain ⟨t,b,done,ran,keep⟩ := all_exact strict (ready.keep ex.kept) post root ok
  have state := post.extend keep
  have pass : Pass (run strict c p r target) w a t b :=
    capture_iff.mpr (choose_iff.mpr ⟨e,after_iff.mpr
      ⟨seq_iff.mpr ⟨u,l,decl,ran⟩,ex.trans keep,state⟩⟩)
  exact ⟨e,t,b,Assign.bind_some_iff.mpr ⟨_,image,Assign.bind_some_iff.mpr ⟨_,done,rfl⟩⟩,
    pass,state,execution_iff.mp pass⟩

end JsProof.Test262.TemporalWrapComposition
