import Test262TemporalRowsScope

/-!
Every row executes the assertion and, when present, the rejection.
A successful call and a caught RangeError extend calendar storage in
different ways. The enclosing environment survives both.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRows
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State seek storedDuration Scope)
open TemporalSeries (Row)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u : World S}
  {a b h : Calendars} {l : Loop} {x : Entry} {k : Key} {strict : Bool}

open TemporalMove (Executes execute)

inductive Body (strict : Bool) (r : Host) (c : Context) (l : Loop) (x : Entry)
    (e : Env) (w : World S) (a : Calendars) (t : World S) (b : Calendars) : Prop where
  | each {i d f} (mode : l.mode = .each)
      (read : bound e x.amount (.object i)) (arg : Span r d w i)
      (localReads : Parameters strict e.target (.object i) x.row)
      (called : Executes strict r c e w a (l.calls x) f t b) :
      Body strict r c l x e w a t b
  | codes {y day env f} (mode : l.mode = .codes y day)
      (code : Initialized (.script strict) (pending e codeKey) codeKey x.row.text env)
      (read : (pending env l.source).read (.script strict) codeKey = some x.row.text)
      (numeric : x.row.convert = some (Values.Number.ofNat x.row.month))
      (called : Executes strict r c (pending env l.source) w a
        (.date l.source ⟨TemporalSeries.Loop.localDate y day x.row,true⟩ :: l.calls x) f t b) :
      Body strict r c l x e w a t b

theorem valueOf {α : Type} {q : Option α} (ok : q.isSome) : ∃ x, q = some x := by
  cases q with
  | none => contradiction
  | some x => exact ⟨x,rfl⟩

theorem missing {α : Type} {q : Option α} (ok : q.isNone) : q = none := by
  cases q with
  | none => rfl
  | some => contradiction

theorem resolved (s : State r c st e w a) (mode : l.mode = .each) (ok : l.ready st x) :
    ∃ i d, bound e x.amount (.object i) ∧ Span r d w i := by
  rw [Loop.ready,mode] at ok
  obtain ⟨d,value⟩ := valueOf ok
  obtain ⟨i,h,slot⟩ := s.priorDuration value
  exact ⟨i,d,h,slot⟩

theorem body (strict : Bool) (s : State r c st e w a) (ok : l.good c st x) :
    ∃ t b, Body strict r c l x e w a t b ∧ Extension w a t b := by
  obtain ⟨ready,done⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨last,ran⟩ := valueOf done
  have localState : State r c (snapshot st) e w a := s.locals rfl (fun h => h)
  cases mode : l.mode with
  | each =>
    rw [Loop.steps,mode] at ran
    obtain ⟨i,d,read,slot⟩ := resolved s mode ready
    obtain ⟨f,t,b,steps,kept,_⟩ := execute strict localState (scope l x st e).1 ran
    exact ⟨t,b,.each mode read slot (parameters _ _ _ _) steps,kept⟩
  | codes y day =>
    rw [Loop.steps,mode] at ran
    rw [Loop.ready,mode] at ready
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ready
    obtain ⟨⟨⟨free,empty⟩,numeric⟩,ne⟩ := ready
    obtain ⟨env,init,_⟩ := (waiting e codeKey).start (.script strict) x.row.text
    have withCode : State r c (snapshot st) env w a :=
      (pushState (k := codeKey) localState (missing empty)).locals rfl init.keeps
    have code : bound (pending env l.source) codeKey x.row.text :=
      (TopLevel.find_other _ ne _).trans init.now
    obtain ⟨f,t,b,steps,kept,_⟩ := execute strict (pushState (k := l.source) withCode (missing free))
      ((scope l x st env).2 _) ran
    exact ⟨t,b,.codes mode init (code.read _).1 numeric steps,kept⟩

end JsProof.Test262.TemporalRows
