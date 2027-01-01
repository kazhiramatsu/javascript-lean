import JFlowArguments

/-!
Compile every declaration from the same source. The syntax budget only
limits which programs can be certified. No call uses it as execution fuel.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Analyze
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Certificate Integers Arguments

structure Entry where
  fn : Flow.Decl
  formula : ReadFormula.Term

abbrev Report := List Entry

def program (entries : Report) := entries.map Entry.fn

def specs (entries : Report) := entries.map fun e => contract e.fn e.formula

def declarations (budget : Nat) : Module → Option Report
  | [] => some []
  | fn::rest => do
    let t ← function budget fn
    if admitted fn t then
      return ⟨fn,t⟩ :: (← declarations budget rest)
    else none

def analyze (budget : Nat) (src : String) : Option Report :=
  match Flow.parse src with
  | .error _ => none
  | .ok m =>
    if m.isEmpty then none
    else if (m.map Flow.Decl.name).Nodup then declarations budget m else none

variable {n : Nat} {src : String} {entries : Report} {m : Module}

inductive Complete (n : Nat) : Report → Prop where
  | nil : Complete n []
  | cons {fn : Flow.Decl} {t : ReadFormula.Term} {es : Report} :
      function n fn = some t → admitted fn t = true → Complete n es → Complete n (⟨fn,t⟩::es)

theorem recovered (compiled : declarations n m = some entries) :
    program entries = m ∧ Complete n entries := by
  induction m generalizing entries with
  | nil => cases compiled; exact ⟨rfl,.nil⟩
  | cons d ds ih =>
    rw [declarations] at compiled
    obtain ⟨t,translated,hit⟩ := Objects.Assign.bind_some_iff.mp compiled
    split at hit
    · next valid =>
      obtain ⟨tail,ok,equal⟩ := Objects.Assign.bind_some_iff.mp hit
      cases equal
      obtain ⟨same,others⟩ := ih ok
      exact ⟨congrArg (List.cons d) same,.cons translated valid others⟩
    · cases hit

theorem aligned (complete : Complete n entries) (m : Module) :
    Aligned n m (program entries) (specs entries) := by
  induction complete with
  | nil => exact .nil
  | cons read valid _ ih => exact .cons (Arguments.proof read valid) ih

structure Analysis (src : String) (n : Nat) (entries : Report) : Prop where
  binding : Flow.parse src = .ok (program entries)
  nonempty : program entries ≠ []
  distinct : ((program entries).map Flow.Decl.name).Nodup
  complete : Complete n entries

theorem sound (compiled : analyze n src = some entries) : Analysis src n entries := by
  unfold analyze at compiled
  split at compiled
  · cases compiled
  · next m parsed =>
    split at compiled
    · cases compiled
    · next nonempty =>
      split at compiled
      · next unique =>
        obtain ⟨rfl,all⟩ := recovered compiled
        exact ⟨parsed,fun empty => nonempty (by rw [empty]; rfl),unique,all⟩
      · cases compiled

theorem Analysis.certificate (a : Analysis src n entries) :
    File src n (program entries) (specs entries) :=
  ⟨a.binding,a.nonempty,a.distinct,aligned a.complete _⟩

theorem checked (compiled : analyze n src = some entries) :
    ModuleResult src (program entries) (specs entries) :=
  (sound compiled).certificate.checked

theorem automatic (ok : (analyze n src).isSome = true) :
    let entries := (analyze n src).get ok
    ModuleResult src (program entries) (specs entries) :=
  checked (Option.some_get ok).symm

end JsProof.JSCert.FlowBridge.Analyze
