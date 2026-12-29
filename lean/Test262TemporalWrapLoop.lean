import Test262TemporalWrapCalls

/-!
The dense two-element literal is iterated using the intrinsic array
iterator. Each iteration creates a separate immutable lexical cell.
Every shorthand property read and every message substitution sees the
value yielded in that iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrap
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalDay (Declare found declare)
open TemporalMatrix (Closed Loop loop)
open TemporalBoundary.Dense (Build build)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j : ObjectId} {d : Amount} {strict opt : Bool} {q : Block}


def cell (label : Text) : V := .primitive (.text label)

def Reads (strict : Bool) (f : Env) (xs : List Assertion) (label : Text) :=
  ∀ x ∈ xs, f.read (.script strict) unitKey = some (cell (x.call label).largest) ∧
    x.text label = x.message ++ label ++ [41]

def Iteration (strict : Bool) (r : Host) (c : Context) (e : Env) (xs : List Assertion)
    (label : Text) (w : World S) (a : Calendars) (t : World S) (b : Calendars) :=
  ∃ g f, Declare (.script strict) e [unitKey] g ∧
    Initialized (.script strict) g unitKey (cell label) f ∧
    Reads strict f xs label ∧ (∀ v, f.assign (.script strict) unitKey v = none) ∧
    Calls strict r c f label xs w a t b

theorem closed {xs : List Assertion} (strict : Bool) (live : Live r c.p w)
    (s : State r.prior c st e w a) (fresh : found e unitKey = none)
    (uses : ∀ x ∈ xs, x.unit.isNone = true)
    (ok : ∀ label ∈ units, tests c st xs label) :
    Closed (Iteration strict r c e xs) units w a := by
  intro label member t b ex
  have vacant : TemporalDay.vacant e [unitKey] := by
    intro k hk
    cases hk with
    | head => exact fresh
    | tail _ h => cases h
  obtain ⟨g,decl,wait,kept,_⟩ := declare (.script strict) (by decide) vacant
  obtain ⟨f,init,_⟩ := wait.start (.script strict) (cell label)
  have next : State r.prior c st f t b :=
    (s.extend ex).locals rfl (fun h => init.keeps (kept _ _ h))
  obtain ⟨u,l,work,post⟩ := callAll strict (live.keep ex.kept) next (ok label member)
  obtain ⟨hit,noWrite⟩ := init.now.read (.script strict)
  refine ⟨u,l,⟨g,f,decl,init,?_,noWrite,work⟩,post⟩
  intro x mem
  have flag := uses x mem
  unfold Assertion.text Assertion.call
  cases eq : x.unit with
  | none => exact ⟨hit,rfl⟩
  | some _ => rw [eq] at flag;contradiction

def Repeated (strict : Bool) (r : Host) (c : Context) (e : Env) (xs : List Assertion)
    (w : World S) (a : Calendars) (t : World S) (b : Calendars) :=
  ∃ i u, Build r.prior w (units.map cell) i u ∧
    Loop r i cell (Iteration strict r c e xs) units u a t b

theorem repeated {xs : List Assertion} (strict : Bool) (live : Ready r c.p w)
    (s : State r.prior c st e w a) (fresh : found e unitKey = none)
    (uses : ∀ x ∈ xs, x.unit.isNone = true)
    (ok : ∀ label ∈ units, tests c st xs label) :
    ∃ t b, Repeated strict r c e xs w a t b ∧ Extension w a t b := by
  have small : (units.map cell).length ≤ Arrays.maxLength := by decide
  obtain ⟨i,u,h⟩ := build r.prior w small
  have ex := same h.2.2 a
  have next := live.keep ex.kept
  have total := closed strict next.live (s.extend ex) fresh uses ok
  obtain ⟨t,b,steps,post⟩ := loop next total h.2.1
  exact ⟨t,b,⟨i,u,h,steps⟩,ex.trans post⟩

end JsProof.Test262.TemporalWrap
