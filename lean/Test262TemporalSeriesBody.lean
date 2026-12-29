import Test262TemporalSeriesCall

/-!
Callback parameters live in fresh mutable cells. Each for-of binding
and its inner date have independent constant cells. No iteration can
replace a Script binding or import the previous block's receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalSeries
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str)
open TopLevel (Env)
open TemporalMerge (Params Calendars Live At Ready put)
open TemporalDay (Statement State Dates Trial Step Host Extension same)

open TemporalDay (Declare Initialized Constructed)
def Parameters (strict : Bool) (global : Object) (x : Row) :=
  ∃ a b c f : Env,
    (Env.mk global []).declare (.script strict) (key "month") .mutable = some a ∧
    a.declare (.script strict) (key "monthCode") .mutable = some b ∧
    b.initialize (key "month") x.number = some c ∧
    c.initialize (key "monthCode") x.text = some f ∧
    f.read (.script strict) (key "month") = some x.number ∧
    f.read (.script strict) (key "monthCode") = some x.text

theorem parameters (strict : Bool) (global : Object) (x : Row) : Parameters strict global x := by
  cases strict <;> exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Body (strict : Bool) (r : Host) (p : Params) (l : Loop) (x : Row) (opt : ObjectId)
    (e : Env) (w : World S) (store : Calendars) (t : World S) (later : Calendars) : Prop where
  | each (method : l.mode = .each) (bound : Parameters strict e.target x)
      (apply : Calls strict r p l x opt e e w store t later) :
      Body strict r p l x opt e w store t later
  | codes {y day z a b f v i u} (method : l.mode = .codes y day z)
      (scope : Declare (.script strict) ⟨e.target,[]⟩ [key "monthCode",key l.id] a)
      (bind : Initialized (.script strict) a (key "monthCode") x.text b)
      (input : b.read (.script strict) (key "monthCode") = some x.text)
      (make : Constructed strict r p opt (Loop.localDate y day x) v e w store i u)
      (init : Initialized (.script strict) b (key l.id) (.object i) f)
      (read : f.read (.script strict) (key "monthCode") = some x.text)
      (numeric : x.convert = some (Values.Number.ofNat x.month))
      (apply : Calls strict r p l x opt e f u (put store i p.system) t later) :
      Body strict r p l x opt e w store t later

variable {S : Type} {p : Params} {w : World S} {r : Host} {e : Env} {d : Dates}
  {store : Calendars} {opt : ObjectId} {x : Row} {l : Loop}

theorem body (strict : Bool) (ready : State r p opt d e w store) (ok : l.good p d x) :
    ∃ t later, Body strict r p l x opt e w store t later ∧ Extension w store t later := by
  cases method : l.mode with
  | each =>
    cases found : d (key l.id) with
    | none => simp only [Loop.good,method,found] at ok; contradiction
    | some v =>
      simp only [Loop.good,method,found] at ok
      obtain ⟨i,access,receiver⟩ := ready.date found
      obtain ⟨t,later,applied,kept⟩ := calls strict ready receiver access ok
      exact ⟨t,later,.each method (parameters _ _ _) applied,kept⟩
  | codes year day change =>
    cases hit : createDate p.system p.kind (Loop.localDate year day x) with
    | none => simp only [Loop.good,method,hit] at ok; contradiction
    | some v =>
      simp only [Loop.good,method,hit] at ok
      obtain ⟨before,valid⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨unique,number⟩ := Bool.and_eq_true_iff.mp before
      obtain ⟨a,scope,init,_,_⟩ :=
        TemporalDay.declare (.script strict) unique (e := ⟨e.target,[]⟩) (fun _ _ => rfl)
      obtain ⟨b,bind,next⟩ := init.start (.script strict) x.text
      obtain ⟨i,u,made⟩ := TemporalDay.construct strict ready hit
      obtain ⟨f,initialized,_⟩ := next.start (.script strict) (.object i)
      obtain ⟨t,later,applied,kept⟩ := calls strict (ready.extend made.kept) made.fresh initialized.now valid
      exact ⟨t,later,.codes method scope bind (bind.now.read _).1 made initialized
        ((initialized.keeps bind.now).read _).1 (of_decide_eq_true number) applied,made.kept.trans kept⟩

end JsProof.Test262.TemporalSeries
