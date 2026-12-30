import Test262AwaitNameRead
import Test262AwaitNameHeap
import Test262StaticArrowRun
import NumberPrecision

/-!
Local Script declarations evaluate without invoking the declared functions. Preserve the strict directive on an empty statement value and respect the explicit undefined returned by each assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitName
open JsProof.Objects
open GeneratorMeta (V fn key num)
open FunctionNew (Store deny)
open TopLevel (varProperty)
open TargetSuper (origin fresh lexically)
open CallTarget (read global root)

open StaticArrow (appendValue directive finishScript expected)
open JsProof.Values (Number)

def Form.probe : Form → Bool
  | .asyncDecl _ | .variable .. => true
  | _ => false

def accepted : Form → Bool
  | .asyncDecl n => decide (n ≤ 999999)
  | .variable n v => decide (n ≤ 999999 ∧ n = v)
  | _ => true

def approved (p : Program) := decide (p.refEscaped.isSome = p.form.probe) && accepted p.form

def Admitted (strict : Bool) (p : Program) :=
  Allows (strict || !p.form.probe) false false .binding p.escaped ∧
  p.refEscaped.isSome = p.form.probe ∧
  ∀ e, p.refEscaped = some e → Allows strict false false .reference e

def Checked (strict : Bool) : Form → Prop
  | .asyncDecl _ => AsyncBound
  | .variable n v => Variable strict n ∧
    (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧ num n = num v
  | .classDecl => Declaration strict
  | .classExpr => Expression strict

theorem checked {p : Program} (strict : Bool) (ok : approved p = true) :
    Checked strict p.form := by
  have h := (Bool.and_eq_true _ _).mp ok |>.2
  cases f : p.form with
  | asyncDecl => exact asynchronous
  | «variable» n v =>
    rw [f] at h
    obtain ⟨small,same⟩ := of_decide_eq_true (show decide (n ≤ 999999 ∧ n = v) = true from h)
    exact ⟨initialized _ _,Number.natural_exact (Nat.le_trans small (by decide)),congrArg num same⟩
  | classExpr => exact expression strict
  | classDecl => exact declared strict

def Finished (strict probe : Bool) :=
  finishScript (appendValue (directive strict) (.normal (if probe then some .undef else none))) =
    .normal (if probe then .undef else expected strict)

theorem finish (strict probe : Bool) : Finished strict probe := by
  cases strict <;> cases probe <;> rfl

def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧ Admitted strict p ∧ Checked strict p.form ∧ Finished strict p.form.probe

theorem evaluated {p : Program} (strict : Bool) (ok : approved p = true) :
    Observed strict p :=
  ⟨ok,⟨(allows_iff ..).mpr ⟨rfl,rfl⟩,
      of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).1,fun _ _ => (allows_iff ..).mpr ⟨rfl,rfl⟩⟩,
    checked strict ok,finish ..⟩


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
    Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,scanned scan,parsed,run.1⟩

end JsProof.Test262.AwaitName
