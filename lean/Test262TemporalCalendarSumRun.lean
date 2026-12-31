import Test262TemporalCalendarSumReject

/-!
Alternate declarations and exception checks in one growing heap. Every later argument expression can refer to its original binding. A successful trace must have caught at least one exception.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CalendarSum (reason Excluded excluded)
open Resolution (save Saved)
open TemporalDurationExcess (action signs adjust Sign)
open TemporalInvalid (Realm Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (ValueSlot Resolved resolved)
open GeneratorMeta (V key ascii)
variable {S : Type}

inductive Statement where
  | declaration (name : String) (ns : List Int)
  | attempt (name : String) (arg : Argument) (msg : Text)
  deriving Lean.ToExpr

structure Program where
  subtract : Bool
  body : List Statement
  deriving Lean.ToExpr

def accepts (sub : Bool) (xs : Locals) (seen : Bool) : List Statement → Bool
  | [] => seen
  | .declaration name ns :: rest => decide (lookup name xs = none) &&
    (init ns).any fun d => accepts sub ((name,d)::xs) seen rest
  | .attempt name q msg :: rest => fails sub xs name q msg && accepts sub xs true rest

def check (p : Program) := accepts p.subtract [] false p.body

inductive Trace (strict : Bool) (r : Realm) (sub : Bool) :
    Locals → Ids → World S → Bool → List Statement → World S → Prop where
  | done {xs ids w} : LiveBindings r w xs ids → Trace strict r sub xs ids w true [] w
  | declaration {xs ids w seen name ns i d t rest z} :
      lookup name xs = none → Declared strict r w ns d i t →
      Trace strict r sub ((name,d)::xs) (bind ids name i) t seen rest z →
      Trace strict r sub xs ids w seen (.declaration name ns :: rest) z
  | attempt {xs ids w seen name q msg t rest z} :
      Rejected strict r w ids name sub q msg t → Trace strict r sub xs ids t true rest z →
      Trace strict r sub xs ids w seen (.attempt name q msg :: rest) z

variable {w : World S} {r : Realm} {sub : Bool} {xs : Locals} {ids : Ids}

theorem trace {seen body} (strict : Bool) (h : Home r sub w) (locals : LiveBindings r w xs ids)
    (ok : accepts sub xs seen body = true) :
    ∃ z, Trace strict r sub xs ids w seen body z ∧ w.extendsHeap z := by
  induction body generalizing w xs ids seen with
  | nil =>
    rw [accepts] at ok
    subst seen
    exact ⟨_,.done locals,World.unchanged _⟩
  | cons x rest ih =>
    cases x with
    | declaration name ns =>
      rw [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨fresh,ok⟩ := ok
      cases eq : init ns with
      | none => rw [eq] at ok; cases ok
      | some d =>
        rw [eq,Option.any_some] at ok
        obtain ⟨i,t,step,wt⟩ := declare strict h eq
        obtain ⟨z,tail,tz⟩ := ih (h.keep wt) ((locals.keep wt).add step.slot) ok
        exact ⟨_,.declaration fresh step tail,World.append wt tz⟩
    | attempt name arg label =>
      rw [accepts,Bool.and_eq_true] at ok
      obtain ⟨t,step,wt⟩ := rejectCall strict h locals ok.1
      obtain ⟨z,tail,tz⟩ := ih (h.keep wt) (locals.keep wt) ok.2
      exact ⟨_,.attempt step tail,World.append wt tz⟩

def Executed (strict : Bool) (r : Realm) (w : World S) (p : Program) (z : World S) :=
  Trace strict r p.subtract [] (fun _ => none) w false p.body z

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r : Realm} {w : World S}, Home r p.subtract w →
    ∃ t, Executed strict r w p t ∧ w.extendsHeap t

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r w h
  exact trace strict h (xs := []) (ids := fun _ => none) (fun _ _ eq => by cases eq) ok

theorem realized {p} (ok : check p = true) (strict : Bool) :
    ∃ r, ∃ w t : World Unit, Home r p.subtract w ∧ Executed strict r w p t := by
  obtain ⟨r,w,h⟩ := present p.subtract
  obtain ⟨_,done,_⟩ := verified ok strict h
  exact ⟨_,_,_,h,done⟩

end JsProof.Test262.TemporalCalendarSum
