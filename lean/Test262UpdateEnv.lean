import Test262UpdateEnvEval
import Test262UpdateEnvRecreate
import Test262UpdateEnvDeleted

/-!
The top-level Script gives the sloppy and strict-write paths distinct
proofs. The strict closure is local to the second path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)
open Objects.Compound.Env (Record Context)
open CompoundEnv (Outer initial property create callback context referenceError referenceMatch
  increment require_eq)
def guardFalse (h : World) (body : World → Option World) : Option World :=
  if Objects.Properties.truthy (flag false) then body h else some h

theorem skipped (h : World) (body : World → Option World) :
    guardFalse h body = some h := rfl

def Program.run : Program → Option World
  | .recreate test => test.plan.run test
  | .deleted test => test.check
  | .never op => guardFalse Builtin.start (fun h => do
      let (.normal _,t) ← Objects.Update.run (Update.actions ⟨"arguments",[]⟩) op h | none
      return t)
  | .builtin op => do
    let (.normal _,t) ← Objects.Update.run (Builtin.actions Builtin.exampleText) op Builtin.start
      | none
    return t

def Program.check (p : Program) := p.run.isSome

inductive Passed : Program → World → Prop where
  | recreate {test : Recreate} : test.plan.Passed test h → Passed (.recreate test) h
  | deleted {test : Deleted} : test.Passed h → Passed (.deleted test) h
  | never : (∀ call, guardFalse Builtin.start call = some Builtin.start) →
      Passed (.never op) Builtin.start
  | builtin : (∀ left right, Objects.Update.run
        (Builtin.actions (left ++ GeneratorMeta.ascii "function" ++ right)) op Builtin.start =
        some (.normal Builtin.nan,Builtin.finish)) →
      Passed (.builtin op) Builtin.finish

variable {p : Program} {h : World}
theorem run_iff : p.run = some h ↔ Passed p h := by
  constructor
  · intro ok
    cases p with
    | recreate => exact .recreate (recreate_iff.mp ok)
    | deleted => exact .deleted (strict_iff.mp ok)
    | never => cases ok; exact .never (skipped _)
    | builtin op =>
      rw [Program.run,Objects.Update.run_iff.mpr (Builtin.no_eval Builtin.example_ok op)] at ok
      cases ok
      exact .builtin (fun _ _ => Builtin.any_native _ _ op)
  · intro proof
    cases proof with
    | recreate ran => exact recreate_iff.mpr ran
    | deleted ran => exact strict_iff.mpr ran
    | never => rfl
    | @builtin op _ =>
      rw [Program.run,Objects.Update.run_iff.mpr (Builtin.no_eval Builtin.example_ok op)]
      rfl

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
end JsProof.Test262.UpdateEnv
