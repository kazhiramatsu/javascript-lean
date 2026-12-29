import Test262TypedSortGateRun

/-!
The two copy methods use the default helper roster. On engines
without immutable factories this is the mutable roster. The sort
scripts explicitly exclude immutable factories. The observed factory
roster is independently checked by the host adapter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout target callbackId firstId secondId)
open TypedArrayIndex (Sample Prepared)
open KeyedTable.Read (Reader take datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family raises create binding same finish nat)

def verify (p : Program) :=
  p.sample.check && decide (p.input.length ≤ 10) && p.op.verify

def Proven (p : Program) (f : Factory) (le : Bool) (k : Element) :=
  ∃ mem, Prepared p.sample k f le mem ∧ Checks p f le k mem

def Program.factories (p : Program) (flags : Features) :=
  match p.op with
  | .bad false _ => p.sample.options flags
  | _ => flags.factories

def Program.eligible (p : Program) (flags : Features) : Prop :=
  match p.op with
  | .bad false _ => True
  | _ => flags.immutable = false

theorem roster (p : Program) (flags : Features) (ok : p.eligible flags) :
    p.factories flags = p.sample.options flags := by
  have same : flags.immutable = false → flags.factories = p.sample.options flags := by
    obtain ⟨a,b,c⟩ := flags
    intro off
    cases off
    cases a <;> cases b <;> rfl
  unfold Program.eligible at ok
  unfold Program.factories
  cases hop : p.op with
  | bad copy xs =>
    rw [hop] at ok
    cases copy
    · rfl
    · exact same ok
  | stop n => rw [hop] at ok;exact same ok

def Passed (p : Program) := ∀ flags : Features, p.eligible flags →
  ∀ half le, ∀ f ∈ p.factories flags, Visits (Proven p f le) (p.family.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro flags enabled half le f seen
  rw [roster p flags enabled] at seen
  apply TypedArrayFamily.visits_iff.mpr
  intro k mem
  obtain ⟨bytes,built⟩ := TypedArrayIndex.prepared (s:=p.sample) ok.1.1 mem seen le
  exact ⟨bytes,built,checks built ok.1.2 ok.2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSortGate
