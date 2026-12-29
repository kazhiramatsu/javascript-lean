import Test262TemporalFutureSyntax

/-!
Evaluate the argument before dispatch. A shorthand property becomes a
fresh own data property. A property lookup on it still works after a
preceding successful comparison conversion allocates another object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFuture
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Ready)
open GeneratorMeta (ascii key V)

def text (x : Text) : V := .primitive (.text x)

def literals (ls : List TemporalConstruct.Literal) : List V := ls.map TemporalConstruct.Literal.value

inductive Arguments (r : Realm) (x : Text) (w : World S) :
    Argument → List V → World S → Prop where
  | name : Arguments r x w .name [text x] w
  | annotation {z} : Arguments r x w (.annotation z) [text (stamp z x)] w
  | fields {data v t} : TemporalCalendar.Given r w (text x) (some ⟨data,false⟩) v t →
      Arguments r x w (.fields data) [v] t
  | position {left right} : Arguments r x w (.position left right)
      (literals left ++ text x :: literals right) w

inductive Failure (env : CalendarId.Host) (f : Family) (op : Op) (x : Text) (w : World S) :
    Argument → List V → Prop where
  | name : op = .withCalendar → (¬CalendarId.Accepts env true x) →
      Failure env f op x w .name [text x]
  | annotation {z} : op ≠ .construct → op ≠ .withCalendar →
      z = decide (f = .zonedDateTime) → (¬CalendarId.Accepts env false (stamp z x)) →
      Failure env f op x w (.annotation z) [text (stamp z x)]
  | fields {data v} : op ≠ .construct → op ≠ .withCalendar →
      TemporalCalendar.Locate w (text x) true v → (¬CalendarId.Accepts env true x) →
      Failure env f op x w (.fields data) [v]
  | position {left right payload} : op = .construct → calendarIndex f = some left.length →
      TemporalConstruct.Input.Valid ⟨f,left ++ .missing::right⟩ payload →
      (¬CalendarId.Accepts env true x) →
      Failure env f op x w (.position left right) (literals left ++ text x :: literals right)

variable {S : Type} {w : World S} {x : Text} {a : Argument} {op : Op} {f : Family}

theorem position {left right : List TemporalConstruct.Literal}
    (ok : Argument.check f .construct (.position left right) = true) :
    calendarIndex f = some left.length ∧
    ∃ payload, TemporalConstruct.Input.Valid ⟨f,left ++ .missing::right⟩ payload := by
  rw [Argument.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  cases h : (TemporalConstruct.Input.mk f (left ++ .missing::right)).evaluate with
  | none => rw [h] at ok; cases ok.2
  | some payload => exact ⟨_,TemporalConstruct.valid h⟩

theorem arguments (r : Realm) (env : CalendarId.Host) (w : World S)
    (mem : x ∈ calendars) (ok : a.check f op = true) :
    ∃ args t, Arguments r x w a args t ∧ w.extendsHeap t ∧
      ∀ u, t.extendsHeap u → Failure env f op x u a args := by
  have no := bare env mem
  cases a with
  | name =>
    have eq : op = .withCalendar := by cases op <;> first | rfl | cases ok
    exact ⟨_,_,.name,World.unchanged _,fun _ _ => .name eq no⟩
  | annotation z =>
    have ne : op ≠ .construct := by intro eq; subst op; cases ok
    have nw : op ≠ .withCalendar := by intro eq; subst op; cases ok
    have e : z = decide (f = .zonedDateTime) := by
      cases op <;> first | cases ok | exact of_decide_eq_true ok
    exact ⟨_,_,.annotation,World.unchanged _,fun _ _ => .annotation ne nw e (annotated env mem z)⟩
  | fields data =>
    have ne : op ≠ .construct := by intro eq; subst op; cases ok
    have nw : op ≠ .withCalendar := by intro eq; subst op; cases ok
    obtain ⟨_,_,make,keep,get⟩ := TemporalCalendar.given r w (text x) (some ⟨data,false⟩)
    exact ⟨_,_,.fields make,keep,fun u e => .fields ne nw (get u e) no⟩
  | position left right =>
    have eq : op = .construct := by cases op <;> first | rfl | cases ok
    subst op
    obtain ⟨atArg,payload,valid⟩ := position ok
    exact ⟨_,_,.position,World.unchanged _,fun _ _ => .position rfl atArg valid no⟩

end JsProof.Test262.TemporalFuture
