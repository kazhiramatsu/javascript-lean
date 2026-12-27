import Test262AssignmentGlobalObserve

/-!
Whole non-strict Script, including the initial global transition.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentGlobal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global initial scope ctx binding)
open Objects.Compound.Env (Record Resolves resolve_iff)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)

def Program.run (p : Program) : Option World := do
  let h ← p.prepare
  let t ← p.write h
  p.finish t

def Program.check (p : Program) := p.run.isSome

def Passed (p : Program) (u : World) : Prop :=
  ∃ h t, p.prepare = some h ∧ p.Written h t ∧
    Objects.Assignment.Executes p.action h (.normal p.value,t) ∧ p.Observed t u

variable {p : Program} {h : World}

theorem run_iff : p.run = some h ↔ Passed p h := by
  unfold Program.run
  constructor
  · intro ok
    obtain ⟨_,prep,ok⟩ := unpack ok
    obtain ⟨_,write,done⟩ := unpack ok
    have written := write_iff.mp write
    exact ⟨_,_,prep,written,written.executed,observe_iff.mp done⟩
  · rintro ⟨_,_,prep,written,_,done⟩
    exact repack prep (repack (write_iff.mpr written) (observe_iff.mpr done))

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
end JsProof.Test262.AssignmentGlobal
