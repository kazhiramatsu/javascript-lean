import Test262AssignmentEnvRules

/-!
Sloppy scripts only. The actual assignment, the change of resolution
during RHS evaluation and both source observations are required.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Env (Context Record Resolves resolve_iff)
open CompoundEnv (Outer property unsupported load context)

def Plan.returned (h : World) (plan : Plan) : Option V :=
  match plan.inner with
  | .object id _ => ObjectBox.read h id property
  | .frame _ => CompoundEnv.readReturned h

def Program.run (p : Program) : Option World := do
  let h ← p.plan.execute
  let inner ← p.plan.returned h
  guard (ObjectBox.strict inner p.inside)
  let outer ← Outer.finish h p.plan.outer
  guard (ObjectBox.strict outer p.outside)
  return h

def Program.check (p : Program) := p.run.isSome

def Passed (p : Program) (h : World) : Prop :=
  p.plan.Saved h ∧
    (∀ global, Objects.Assignment.Executes (p.plan.actions global) p.plan.start
      (.normal p.plan.result,h)) ∧
    ∃ inner outer, p.plan.returned h = some inner ∧ ObjectBox.strict inner p.inside = true ∧
      Outer.finish h p.plan.outer = some outer ∧ ObjectBox.strict outer p.outside = true

variable {h : World} {p : Program}

theorem run_iff : p.run = some h ↔ Passed p h := by
  unfold Program.run
  constructor
  · intro ok
    obtain ⟨_,exec,more⟩ := unpack ok
    obtain ⟨inner,got,more⟩ := unpack more
    obtain ⟨_,first,more⟩ := unpack more
    obtain ⟨outer,final,more⟩ := unpack more
    obtain ⟨_,second,done⟩ := unpack more
    cases done
    have saved := execute_iff.mp exec
    exact ⟨saved,saved.executed,inner,outer,got,guarded first,final,guarded second⟩
  · rintro ⟨saved,_,_,_,got,a,final,b⟩
    refine repack (execute_iff.mpr saved) (repack got
      (repack (x := ()) ?_ (repack final (repack (x := ()) ?_ rfl))))
    · rw [a];rfl
    · rw [b];rfl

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
end JsProof.Test262.AssignmentEnv
