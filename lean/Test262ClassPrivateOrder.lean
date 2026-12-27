import Test262ClassPrivateOrderResult

/-!
Whole Script certificates. The same strict class body executes in
either Script mode. Its reference is resolved separately from the
source property access and the eventual private-slot lookup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Actions Executes)

def Program.run (_ : Bool) (p : Program) : Option World := do
  let (address,h) ← p.subject.setup
  let out ← attempt h p.subject address
  observed address out p.expected

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

def Passed (_ : Bool) (p : Program) (z : World) :=
  ∃ a h out, Enter p.subject a h ∧ Attempt h p.subject a out ∧ Observed a out p.expected z

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,setup,ok⟩ := unpack ok
    obtain ⟨_,ran,observed⟩ := unpack ok
    exact ⟨_,_,_,setup_iff.mp setup,attempt_iff.mp ran,observed_iff.mp observed⟩
  · rintro ⟨_,_,_,setup,ran,observed⟩
    exact repack (setup_iff.mpr setup) (repack (attempt_iff.mpr ran) (observed_iff.mpr observed))

theorem Passed.stamp {value expected : Text}
    (ok : Passed strict ⟨.stamp value,.stored expected⟩ h) :
    expected = value ∧ ∃ a t u,
      Enter (.stamp value) (some a) t ∧ Classes.findSlot t a = none ∧
      Adopted value (accessor t).heap a u ∧ h = Classes.putSlot u a (.field (.text value)) ∧
      Classes.findSlot h a = some (.field (.text value)) := by
  obtain ⟨addr,t,⟨tag,out⟩,entered,ran,seen⟩ := ok
  obtain ⟨ret,a,eq,rfl,read⟩ := seen
  cases eq
  obtain ⟨u,adopted,rfl,rfl,stored⟩ := stamp_witness entered.missing ran
  cases Option.some.inj (read.symm.trans stored)
  exact ⟨rfl,a,t,u,entered,entered.missing,adopted,rfl,Classes.find_put ..⟩

theorem Passed.single {pattern : Pattern} {n : Nat}
    (ok : Passed strict ⟨.single pattern n,.type⟩ h) :
    ∃ a t, Enter (.single pattern n) (some a) t ∧ Classes.findSlot t a = none ∧
      h = (pattern.prepare n t).heap := by
  obtain ⟨addr,t,out,entered,ran,seen⟩ := ok
  cases addr with
  | none => cases ran
  | some a =>
    cases Option.some.inj ((single_missing pattern n entered.missing).symm.trans (single_iff.mpr ran))
    exact ⟨a,t,entered,entered.missing,seen.2⟩

theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2
end JsProof.Test262.ClassPrivateOrder
