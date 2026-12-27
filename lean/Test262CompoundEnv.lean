import Test262CompoundEnvRecreate
import Test262CompoundEnvDeleted
import Test262CompoundEnvShadow

/-!
Every source is compiled as a sloppy Script. The nested strict
closure is part of the source itself. This proof gives no claim about
prefixing the whole Script with a strict-mode directive.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator Binary)
open Objects.Compound.Env (Record Context)

def Program.run : Program → Option World
  | .recreate test => test.plan.run test
  | .deleted test => test.check
  | .shadow test => test.check

def Program.check (p : Program) := p.run.isSome

inductive Passed : Program → World → Prop where
  | recreate {test : Recreate} : test.plan.Passed test h → Passed (.recreate test) h
  | deleted {test : Deleted} : test.Passed h → Passed (.deleted test) h
  | shadow {test : Shadow} : test.Passed h → Passed (.shadow test) h

variable {p : Program} {h : World}
theorem run_iff : p.run = some h ↔ Passed p h := by
  constructor
  · intro ok
    cases p with
    | recreate => exact .recreate (recreate_iff.mp ok)
    | deleted => exact .deleted (strict_iff.mp ok)
    | shadow => exact .shadow (shadow_iff.mp ok)
  · intro proof
    cases proof with
    | recreate ran => exact recreate_iff.mpr ran
    | deleted ran => exact strict_iff.mpr ran
    | shadow ran => exact shadow_iff.mpr ran

theorem check_iff : p.check = true ↔ ∃ last, Passed p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed p h) (b : Passed p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  strict = false ∧ ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) : Pass false (script false src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨rfl,ts,p,h,lexedWith lexAll bind comment lex false,read,ok⟩

theorem no_strict_script (source : String) : ¬ Pass true source := by
  intro bad
  cases bad.1
end JsProof.Test262.CompoundEnv
