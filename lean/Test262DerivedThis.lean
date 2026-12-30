import Test262DerivedThisRead
import Test262DerivedThisOrder
import Test262DerivedThisProbe

/-!
Class constructors and field initializers always use strict mode. Top-level var and class declarations use the selected Script goal. An assertion's expected error constructor and any expected receiver or count must match the corresponding operational result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DerivedThis
open JsProof.Objects
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open TargetSuper (Why fresh origin Build)
open TopLevel (varProperty)
open CallTarget (global root initial read)

def observations := [true,true,true]
def trials : List Trial :=
  [⟨asReference .duplicate,1,1⟩,⟨asReference .duplicate,0,1⟩,⟨asReference .duplicate,1,1⟩]
def errorsSeen :=
  [asReference .uninitialized,asReference .uninitialized,asReference .uninitialized,
    asReference .uninitialized,asReference .duplicate,asReference .uninitialized]

def Claims : Program → Prop
  | .field inside before seen =>
    inside = asReference .uninitialized ∧ before = asReference .uninitialized ∧
      seen = observations
  | .order n seen => n = 1 ∧ seen = trials
  | .access seen => seen = errorsSeen

def approved : Program → Bool
  | .field i b seen => decide (i = asReference .uninitialized ∧ b = asReference .uninitialized ∧ seen = observations)
  | .order n seen => decide (n = 1 ∧ seen = trials)
  | .access seen => decide (seen = errorsSeen)

theorem approved_iff : approved p = true ↔ Claims p := by
  cases p <;> exact decide_eq_true_iff

def Effects (strict : Bool) : Program → Prop
  | .field .. => Probe.Observed strict ∧ Probe.self ≠ .object 9
  | .order .. => Order.Observed strict
  | .access .. => Access.Cases ∧ Access.ObjectsDone strict

theorem effects (strict : Bool) (p : Program) : Effects strict p := by
  cases p with
  | field => exact ⟨Probe.observed _,by decide⟩
  | order => exact Order.observed _
  | access => exact ⟨Access.cases_ok,Access.object_cases _⟩


def Counts (h : Store) (t : Trial) :=
  read h Order.fCount (num t.fCalls) ∧ read h Order.baseCount (num t.bases) ∧
    t.isReference = asReference .duplicate ∧
    TargetSuper.value (Order.prior h) = (.ok 12,Order.prior h)

def Matches : Program → Prop
  | .field _ _ seen =>
    ∃ a b c, seen = [a,b,c] ∧
      read Probe.finalState Probe.fieldThis (if a then Probe.self else .object 9) ∧
      read Probe.finalState Probe.capturedThis (if b then Probe.self else .object 9) ∧
      read Probe.finalState Probe.bodyThis (if c then Probe.self else .object 9) ∧
      read Probe.finalState Probe.result Probe.self
  | .order n seen =>
    read Order.first Order.baseCount (num n) ∧
    ∃ a b c, seen = [a,b,c] ∧
      Counts Order.second a ∧ Counts Order.third b ∧ Counts Order.fourth c
  | .access seen =>
    seen = [.uninitialized,.uninitialized,.uninitialized,.uninitialized,
      .duplicate,.uninitialized].map asReference

theorem matched {p : Program} (claims : Claims p) : Matches p := by
  cases p with
  | field i b seen =>
    obtain ⟨_,_,rfl⟩ := claims
    exact ⟨true,true,true,rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩
  | order n seen =>
    obtain ⟨rfl,rfl⟩ := claims
    exact ⟨get_iff.mpr rfl,⟨true,1,1⟩,⟨true,0,1⟩,⟨true,1,1⟩,rfl,
      ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩,⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩,
      ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩⟩
  | access => exact claims

def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧ Claims p ∧ Matches p ∧ Effects strict p ∧
    ∀ e, asReference e = true →
      (e = .duplicate ∨ e = .uninitialized) ∧
      Get deny errors.heap 8 (key "constructor") (.object 8) 2 (.normal (.object 7),errors.heap) ∧
      errors.instanceTest (.object 8) 7 = some true

theorem evaluated {p} (strict : Bool) (ok : approved p = true) : Observed strict p :=
  ⟨ok,approved_iff.mp ok,matched (approved_iff.mp ok),effects strict _,fun e => (reference_iff e).mp⟩


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Runtime.Lex.Scanned false false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,AsyncFromSync.scanned scan,parsed,run.1⟩

end JsProof.Test262.DerivedThis
