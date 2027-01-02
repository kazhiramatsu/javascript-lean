import JModelStackVisit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.StackPrograms
open Test262 JsProof.Values
open Test262.ErrorFamily (Family)
open Test262.StackAccess (Store)
open Test262.StackProbe (group)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {strict : Bool} {src : String}
  {h t : Store} {fs : List Family}
open JsProof.Values (Text)
open Test262.GlobalVisibility (ascii)
open Test262.StackAccess (Role home)
open Test262.ErrorRender (text)

namespace Inspect
open Test262.StackProbe

def stepped (m : StackProbe.Mode) : StackProbe.Program → Prop
  | .own msg present g p => m = .own ∧ present = false ∧
      g = ascii "function" ∧ p = ascii "function" ∧
      ∃ t, Series.Path (StackVisit.Probe.check false msg) StackAccess.start group t ∧ StackProbe.Frame t
  | .names msg a b seen e pe json copy =>
    m = .names ∧ a = 1 ∧ b = 1 ∧ seen = false ∧ e = false ∧ pe = false ∧
      json = ascii "{}" ∧ copy = false ∧
      ∃ t, Series.Path (StackVisit.Probe.check true msg) StackAccess.start group t ∧ StackProbe.Frame t
  | .property g n p a =>
    m = .property ∧ g = ascii Role.get.label ∧ n = Role.get.length ∧
      p = ascii Role.set.label ∧ a = Role.set.length ∧
      Series.Path (fun h _ t => Helper h t) StackAccess.start [()] (deleted StackAccess.start)

theorem exact_result {m p} : Observed m p ↔ stepped m p := by
  cases p <;> simp only [Observed,stepped,StackVisit.Probe.each,Series.one]

theorem file {m} :
    Pass m strict src ↔ Accepted sys s lex parse strict src (stepped m) :=
  Series.file (fun _ => exact_result)

end Inspect

namespace Guard
open Test262.StackGuard

def stepped (helper : Bool) (p : StackGuard.Program) :=
  helper = true ∧ StackAccess.Visible .set ∧
    (∃ t, Series.Path (StackGuard.Step p.code) p.code.first group t ∧ p.finished t) ∧
    match p with
    | .badInput .. => True
    | .integrity _ _ _ a b => a = false ∧ b = false
    | .own _ v e .. => v = e

theorem exact_result {helper p} : Observed helper p ↔ stepped helper p := by
  cases p <;> simp only [Observed,stepped,StackGuard.Runs,StackVisit.Guard.loop]

theorem file {helper} :
    Pass helper strict src ↔ Accepted sys s lex parse strict src (stepped helper) :=
  Series.file (fun _ => exact_result)

end Guard

namespace Data
open Test262.StackData

def stepped (helper : Bool) (p : StackData.Program) :=
  StackAccess.Visible .set ∧
    match p with
    | .native x => helper = true ∧ x.Matches ∧
       ∃ t, Series.Path (fun a f b => Action x f a b) StackAccess.start group t ∧ StackProbe.Frame t
    | .other xs => helper = false ∧ Matches xs ∧
       ∃ t, Series.Path StackVisit.Data.literal StackAccess.start xs t ∧ StackProbe.Frame t

theorem exact_result {helper p} : Observed helper p ↔ stepped helper p := by
  cases p <;> simp only [Observed,stepped,StackVisit.Data.loop,StackVisit.Data.sequence]

theorem file {helper} :
    Pass helper strict src ↔ Accepted sys s lex parse strict src (stepped helper) :=
  Series.file (fun _ => exact_result)

end Data

namespace Borrow
open Test262.StackBorrow
open Test262.StackData (installed Round)

def stepped : StackBorrow.Program → Prop
  | .cross msg _ a b _ x y => StackAccess.Visible .set ∧ Across msg a.value b.value x y
  | .delete msg _ _ _ v .. => StackAccess.Visible .get ∧ StackAccess.Visible .set ∧
      ∃ t, Series.Path (StackBorrow.Step (.delete msg v)) StackAccess.start group t ∧ StackProbe.Frame t
  | .assign p msg _ v _ top => StackAccess.Visible .get ∧
      Assign afterPlain StackAccess.start.nodes.length (text p.value)
        (.normal (),installed afterPlain StackAccess.start.nodes.length fake p.value) ∧
      Round afterPlain StackAccess.start.nodes.length fake p.value ∧
      ∃ t, Series.Path (StackBorrow.Step (.assign msg v)) afterPlain group t ∧
        Assign t home (text top) (.typeError,t)

theorem exact_result {m p} : Observed m p ↔ stepped p ∧ Tests m p := by
  cases p <;> simp only [Observed,StackBorrow.Runs,stepped,StackVisit.Borrow.loop]

theorem file {m} :
    Pass m strict src ↔ Accepted sys s lex parse strict src (fun p => stepped p ∧ Tests m p) :=
  Series.file (fun _ => exact_result)

end Borrow

end JsProof.JSCert.Registered.StackPrograms
