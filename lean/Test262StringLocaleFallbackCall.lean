import Test262StringLocaleFields
import Test262StringCaseFallbackRead

/-! The ordered fallback inspector observes both conversion methods.
The locale operation keeps the same receiver and heap, requiring a
finite input observation only after normal conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringLocaleFallback
open Objects
open StringScripts (State World)
open StringLocale (site initial)
open StringSplitOrder (Methods Entries ops)
open StringFallbackOrder (Fallback)
open Values (Text)
abbrev Goal := StringCaseFallback.Goal

structure Program where
  name : String
  fields : Entries
  direction : Strings.Casing.Direction
  goal : Goal
  deriving Lean.ToExpr

def Program.start (p : Program) : World :=
  match p.goal with
  | .value _ _ => initial
  | .caught result _ _ => StringCalls.remember result .undef initial

def Program.prepare (p : Program) : Option (World × Methods) := do
  let (v,t,ms) ← StringSplitOrder.load p.start [] (.object p.fields)
  let u ← StringMethodLoan.transfer (site p.direction) (StringCalls.remember p.name v t)
    (.binding p.name)
  return (u,ms)

def Prepared (p : Program) (h : World) (ms : Methods) :=
  ∃ v t, StringSplitOrder.Loaded p.start [] (.object p.fields) v t ms ∧
    StringMethodLoan.Transferred (site p.direction)
      (StringCalls.remember p.name v t) (.binding p.name) h

theorem prepared {p : Program} (hit : p.prepare = some (h,ms)) : Prepared p h ms := by
  obtain ⟨⟨v,t,fs⟩,allocate,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨u,set,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨v,t,StringSplitOrder.loaded allocate,StringMethodLoan.transferred set⟩

def invoke (p : Program) (ms : Methods) (h : World) :
    Option (Except Strings.Entrance.Failure Text × World) := do
  let .object i ← h.extra.read p.name | none
  let m := site p.direction
  let (.normal fn,t) ← m.lookup h (.object i) | none
  if fn = m.value then
    let _ ← StringFallbackOrder.inspect ms t i
    Strings.LocaleCase.run Strings.LocaleCase.admitted p.direction (ops ms) t (.object i)
  else none

def Entered (p : Program) (h : World) (i : ObjectId) (t : World) :=
  h.extra.read p.name = some (.object i) ∧
  StringMethodLoan.Resolved (site p.direction) h (.object i) t

theorem entered (ok : invoke p ms h = some answer) :
    ∃ i t out, Entered p h i t ∧ Fallback ms t i out ∧
      Strings.LocaleCase.run Strings.LocaleCase.admitted p.direction (ops ms) t (.object i) = some answer := by
  obtain ⟨value,found,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next i =>
    obtain ⟨read,look,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next fn t =>
      split at rest
      next eq =>
        subst fn
        obtain ⟨out,ordered,done⟩ := Assign.bind_some_iff.mp rest
        exact ⟨i,t,out,⟨found,StringMethodLoan.resolved look⟩,
          StringFallbackOrder.inspected ordered,done⟩
      next => cases rest
    next => cases rest
  next => cases rest

def Returned (p : Program) (ms : Methods) (h : World) (s : Text) (t : World) :=
  ∃ i u out, Entered p h i u ∧ Fallback ms u i out ∧ out.2 = t ∧
    Strings.LocaleCase.Normal Strings.LocaleCase.admitted p.direction (ops ms) u (.object i) s t ∧
    ∀ host, Strings.LocaleCase.Observed host →
      Strings.LocaleCase.execute host p.direction (ops ms) u (.object i) = some (.ok s,t)

def Threw (p : Program) (ms : Methods) (h : World) (s : Text) (t : World) :=
  ∃ i u out, Entered p h i u ∧ Fallback ms u i out ∧ out.2 = t ∧
    StringLocaleFields.Thrown (ops ms) u (.object i) s t ∧
    ∀ host, Strings.LocaleCase.execute host p.direction (ops ms) u (.object i) =
      some (.error (.thrown (.primitive (.text s))),t)

theorem returned (ok : invoke p ms h = some (.ok s,t)) : Returned p ms h s t := by
  obtain ⟨i,u,out,entry,history,run⟩ := entered ok
  have ready := Strings.LocaleCase.normal_iff.mp run
  refine ⟨i,u,out,entry,history,?_,ready,fun _ cond => ready.runs cond.agrees⟩
  obtain ⟨_,_,cast,_⟩ := ready
  exact StringCaseFallback.same_heap history cast

theorem threw (ok : invoke p ms h = some (.error (.thrown (.primitive (.text s))),t)) :
    Threw p ms h s t := by
  obtain ⟨i,u,out,entry,history,run⟩ := entered ok
  have raised := StringLocaleFields.thrown run
  exact ⟨i,u,out,entry,history,StringCaseFallback.same_heap history raised.2,raised,Strings.LocaleCase.failure run⟩

end JsProof.Test262.StringLocaleFallback
