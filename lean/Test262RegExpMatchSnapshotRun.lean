import Test262RegExpMatchReset

/-! One Script takes a snapshot and then writes the original. Another
observes arguments captured by a custom constructor. The iterator is
always consumed after those operations on the exact resulting heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchSnapshot
open Objects
open RegExpMatch
open StringScripts (World)
open Strings.RegExpIteration (Match)

inductive Action where
  | cached (before after : Values.Datum)
  | capture (body : Body) (checks : Checks)
  deriving Lean.ToExpr

structure Program where
  source : Literal
  action : Action
  subject : Values.Text
  expected : List Match
  deriving Lean.ToExpr

def prepare (x : Literal) : Action → Option (Site Body)
  | .cached before _ => indexed x before
  | .capture b _ => if b.returned.valid then begin x b else none

def inspect (q : RegExpMatchAll.Result) (h : World) : Action → Option World
  | .cached _ d => change q h d
  | .capture b x => if observe h b x then some h else none

inductive Applied (q : RegExpMatchAll.Result) (h : World) : Action → World → Prop where
  | reset : Changed q h d t → Applied q h (.cached first d) t
  | capture : Observed h b x → Applied q h (.capture b x) h

theorem applied (ok : inspect q h a = some t) : Applied q h a t := by
  cases a with
  | cached => exact .reset (changed ok)
  | capture b x =>
    rw [inspect] at ok
    split at ok
    next yes => cases ok;exact .capture (observed yes)
    next => cases ok

def execute (p : Program) : Option World := do
  let site ← prepare p.source p.action
  let (.normal q,t) ← site.execute invoke (.primitive (.text p.subject)) | none
  let _ ← RegExpSteps.compile q.matcher
  let u ← inspect q t p.action
  RegExpSteps.compare q .active u p.expected

def check (p : Program) := p.source.valid && (execute p).isSome

def Verified (p : Program) :=
  p.source.valid = true ∧ ∃ site q t code u w, prepare p.source p.action = some site ∧
    site.Executed invoke (.primitive (.text p.subject)) (.normal q,t) ∧
    RegExpSteps.compile q.matcher = some code ∧ Applied q t p.action u ∧
    RegExpSteps.Compared q .active u p.expected w

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨valid,ran⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨valid,?_⟩
  cases hit : execute p with
  | none => rw [hit] at ran;cases ran
  | some w =>
    obtain ⟨site,start,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨c,t⟩,built,rest⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | typeError | throwValue => cases rest
    | normal q =>
      obtain ⟨code,compile,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨u,action,compared⟩ := Assign.bind_some_iff.mp rest
      exact ⟨site,q,t,code,u,w,start,Site.executed built,compile,applied action,
        RegExpSteps.compared compared⟩

end JsProof.Test262.RegExpMatchSnapshot
