import Test262NewCaptureRun

/-!
Distinct certificate profiles for ordinary and cross-realm Scripts. The argument-order laws cover all numeric values produced by the reader and both strictness modes. The host-created realm is required exactly when the foreign Script is selected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NewCapture
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action construct Constructed collect Collected single)
open RelationOrder (Store State bind write read reference key num)
open GeneratorMeta (unpack repack ascii)
open LiteralMethod (Probe)

def check (foreign : Bool) (p : Program) :=
  decide (p.foreign = foreign) && (succeeds false p && succeeds true p)

def Effects (foreign : Bool) (p : Program) :=
  p.foreign = foreign ∧ ∀ strict, ∃ r, Runs strict p r

theorem check_iff (foreign : Bool) (p : Program) : check foreign p = true ↔ Effects foreign p := by
  rw [check,Bool.and_eq_true,decide_eq_true_iff,Bool.and_eq_true]
  constructor
  · rintro ⟨same,a,b⟩
    refine ⟨same,?_⟩
    intro strict
    cases strict
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · rintro ⟨same,both⟩
    exact ⟨same,succeeds_iff.mpr (both false),succeeds_iff.mpr (both true)⟩

def Pass (foreign strict : Bool) (src : String) :=
  ∃ ts p r, LexedWith lex strict src ts ∧ parse ts = some p ∧
    p.foreign = foreign ∧ Runs strict p r

theorem pass_both {raw header body : String} {ts p foreign}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check foreign p = true) (strict : Bool) : Pass foreign strict (script strict raw) := by
  obtain ⟨same,both⟩ := (check_iff foreign p).mp ok
  obtain ⟨r,run⟩ := both strict
  exact ⟨ts,p,r,lexedWith lex bind comment tokens strict,parsed,same,run⟩

theorem replay {foreign strict src} (ok : Pass foreign strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
      p.foreign = foreign ∧ succeeds strict p = true := by
  obtain ⟨ts,p,r,tokens,parsed,same,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,same,succeeds_iff.mpr ⟨r,steps⟩⟩

theorem closed (strict wrapped : Bool) (field arg : Nat) :
    ∃ r, Runs strict (.saved wrapped field arg arg field) r ∧
      RelationOrder.lookup r.heap "x" = if wrapped then none else some (num arg) := by
  cases strict <;> cases wrapped <;> refine ⟨_,⟨rfl,?_⟩,rfl⟩
  all_goals
    intro probe member
    change probe ∈ [Probe.same (num arg) (num arg),.same (num field) (num field)] at member
    cases member with
    | head => rfl
    | tail _ m =>
      cases m with
      | head => rfl
      | tail _ nil => cases nil

theorem foreignOnly (n : Nat) : check false (.other n) = false ∧ check true (.other n) = true :=
  ⟨rfl,rfl⟩

end JsProof.Test262.NewCapture
