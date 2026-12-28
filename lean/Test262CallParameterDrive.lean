import Test262CallParameterCapture

/-!
Retain the generator suspension point and the two separate iterator steps. A missing next or an extra request to an ordinary function cannot falsely count as body execution. The two closures observe the same inner value for arbitrary initialized payloads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallParameter
open Values (Text Datum)
open ParameterScope (Store Frame Cell Closure Capture parameters variables globals Target
  Region Resolves invoked_iff Ticket Dispatch dispatched deliver)
open GeneratorMeta (unpack repack ascii)
open Defaults (lookup)

structure Output where
  caller : Datum
  param : Datum
  last : Datum
  iterator : Destructuring.State

def returnToScript (early : Bool) (u : Activation) (t : Destructuring.State) :
    Option Output := do
  let .value old ← u.project.read "x" globals | none
  let a ← invoke u (firstName early)
  let b ← invoke u (lastName early)
  pure ⟨old,a,b,t⟩

/-- Parameter work is synchronous even for a generator call. Only
the later body capture requires a next request on that generator. -/
def attempt (f : Form) (early : Bool) (outer inner : Datum) (resume : Bool)
    (state : Destructuring.State) : Option Output := do
  let (c,t) ← Rest.collect f early state
  let s ← before early outer
  let (.ok (),u) ← (Rest.element c).run t | none
  let p ← installRest early s inner
  let _ ← deliver f.target.status resume p.project
  let q ← captureBody early p
  returnToScript early q u

theorem phase (f : Form) (p : Store) (resume : Bool) :
    deliver f.target.status resume p = some p ↔ resume = f.resume := by
  constructor
  · exact fun ok => (ParameterScope.delivered ok).1.symm
  · intro h
    subst resume
    unfold ParameterScope.Target.status Form.resume
    cases f.target.deferred <;> rfl

theorem ready (f : Form) (early : Bool) (outer inner : Datum) (s : Destructuring.State) :
    attempt f early outer inner f.resume s =
      some ⟨outer,inner,inner,Rest.finalState s⟩ := by
  cases f with
  | arrow => cases early <;> rfl
  | expr g | decl g => cases early <;> cases g <;> rfl

theorem no_turn (f : Form) (early : Bool) (outer inner : Datum) (s : Destructuring.State) :
    attempt f early outer inner (!f.resume) s = none := by
  cases f with
  | arrow => cases early <;> rfl
  | expr g | decl g => cases early <;> cases g <;> rfl

theorem attempt_iff {f early outer inner resume s out} :
    attempt f early outer inner resume s = some out ↔
      resume = f.resume ∧ out = ⟨outer,inner,inner,Rest.finalState s⟩ := by
  constructor
  · intro ok
    by_cases eq : resume = f.resume
    · subst resume
      rw [ready] at ok
      exact ⟨rfl,(Option.some.inj ok).symm⟩
    · have flip : resume = !f.resume := by
        cases resume <;> cases e : f.resume <;> simp_all only [Bool.not_true, Bool.not_false,
          not_true_eq_false]
      rw [flip,no_turn] at ok
      cases ok
  · rintro ⟨rfl,rfl⟩
    exact ready ..

def drive (f : Form) (early : Bool) (outer : Text) (text : Text) : Option Output := do
  let v ← evaluate f early text
  attempt f early (.text outer) (.text v) f.resume {}

def Trace (f : Form) (early : Bool) (outer : Text) (text : Text) (out : Output) :=
  ∃ v, evaluate f early text = some v ∧
       out = ⟨.text outer,.text v,.text v,Rest.finalState {}⟩

theorem drive_iff {f early outer text out} :
    drive f early outer text = some out ↔ Trace f early outer text out := by
  constructor
  · intro ok
    obtain ⟨v,read,turn⟩ := unpack ok
    exact ⟨v,read,(attempt_iff.mp turn).2⟩
  · rintro ⟨v,read,rfl⟩
    exact repack read (ready ..)

theorem effects {f early outer text out} (ok : drive f early outer text = some out) :
    ∃ v, ScopeEval.Performed false (interval f early) text ⟨⟨"x",some (.text v)⟩,.caller⟩ ∧
      out.caller = .text outer ∧ out.param = .text v ∧ out.last = .text v ∧
      out.iterator.history = [.step true,.step true] := by
  obtain ⟨v,parsed,rfl⟩ := drive_iff.mp ok
  exact ⟨v,eval_scope parsed,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.CallParameter
