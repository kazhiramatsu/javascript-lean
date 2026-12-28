import Test262RegExpSetSite

/-! Resolve RegExp.prototype.test, convert the primitive argument
and resolve the built-in exec dynamically. A bare literal statement
runs creation without calling either method. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSetSite
open Objects
open Values (Text)
open RegExpCursor (Method)
open RegExpMatch (Lookup)
open RegExpSteps (ops)
open RegExpModifier (initial)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (AnswerId)
open RegExpContext (inspectExec CheckedExec checked_exec)

variable {α : Type} {m : Language α} {p : α}

def test (m : Language α) (p : α) (i : ObjectId) (s : Text) (h : World) := do
  if (Method.test.lookup i).check h then
    let (.normal a,t) ← Strings.toText ops.strings h (.primitive (.text s)) | none
    if inspectExec i t .test then m.run p t i a else none
  else none

structure Tested (m : Language α) (p : α) (i : ObjectId) (s : Text) (h : World)
    (result : Outcome State AnswerId) : Prop where
  lookup : (Method.test.lookup i).Read h
  entered : ∃ a t, Strings.Coerced ops.strings h (.primitive (.text s)) .string
    ops.strings.codec.asText (.normal a,t) ∧ CheckedExec i t .test ∧ m.Executed p t i a result

theorem tested (ok : test m p i s h = some result) : Tested m p i s h result := by
  unfold test at ok
  split at ok
  next method =>
    obtain ⟨⟨converted,t⟩,coercion,done⟩ := Assign.bind_some_iff.mp ok
    cases converted with
    | typeError | throwValue => cases done
    | normal a =>
      dsimp only at done
      split at done
      next lookup =>
        exact ⟨Lookup.read method,a,t,Strings.coerce_iff.mp coercion,checked_exec lookup,
          m.checked.mp done⟩
      next => cases done
  next => cases ok

structure Row where
  source : Literal
  query : Option (Text × Bool)
  deriving Lean.ToExpr

abbrev Program := List Row

def observe (m : Language α) (p : α) (i : ObjectId) (h : World) :
    Option (Text × Bool) → Option World
  | none => some h
  | some (s,yes) => do
    let (.normal found,t) ← test m p i s h | none
    if found.isSome = yes then some t else none

inductive Observed (m : Language α) (p : α) (i : ObjectId) (h : World) :
    Option (Text × Bool) → World → Prop where
  | bare : Observed m p i h none h
  | call : Tested m p i s h (.normal found,t) →
      Observed m p i h (some (s,found.isSome)) t

theorem observed (ok : observe m p i h q = some t) : Observed m p i h q t := by
  cases q with
  | none => cases ok;exact .bare
  | some pair =>
    obtain ⟨s,yes⟩ := pair
    obtain ⟨⟨c,v⟩,called,last⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | throwValue | typeError => cases last
    | normal found =>
      change (if found.isSome = yes then some v else none) = some t at last
      split at last
      next agree => cases last;subst yes;exact .call (tested called)
      next => cases last

def execute (m : Language α) : Realm → Program → Option Realm
  | r,[] => some r
  | r,c :: cs => do
    let (p,i,u) ← createRx m r c.source
    let h ← observe m p i u.heap c.query
    execute m {u with heap := h} cs

inductive Ran (m : Language α) : Realm → Program → Realm → Prop where
  | done : Ran m r [] r
  | next {c : Row} {p : α} : Entered m r c.source p i u → Observed m p i u.heap c.query h →
      Ran m {u with heap := h} cs t → Ran m r (c :: cs) t

theorem executed (ok : execute m r cs = some t) : Ran m r cs t := by
  induction cs generalizing r with
  | nil => cases ok;exact .done
  | cons c cs ih =>
    obtain ⟨⟨p,i,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨h,calls,tail⟩ := Assign.bind_some_iff.mp rest
    exact .next (entered made) (observed calls) (ih tail)

def check (m : Language α) (c : Program) := (execute m initial c).isSome
def Verified (m : Language α) (c : Program) := ∃ t, Ran m initial c t

theorem verified (ok : check m c = true) : Verified m c := by
  cases hit : execute m initial c with
  | none => rw [check,hit] at ok;cases ok
  | some r => exact ⟨r,executed hit⟩

end JsProof.Test262.RegExpSetSite
