import Test262GeneratorMetaRead
import Test262GeneratorMetaRun

/-!
The source certificate checks both the actual helper mode and every
observable assertion. Both Script modes produce the same requirements
on this syntax because only explicit receivers can be captured.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

theorem Step.count {s c es t} (ok : Step s c (es,t)) :
    es.length = if c.observes then 1 else 0 := by
  cases ok <;> rfl

theorem Ran.count {s cs es t} (ok : Ran s cs (es,t)) :
    es.length = (cs.filter Command.observes).length := by
  suffices ∀ {out}, Ran s cs out → out.1.length = (cs.filter Command.observes).length from
    this ok
  clear ok
  intro out run
  induction run with
  | done => rfl
  | @more _ c es _ cs tail _ head _ ih =>
    change (es ++ tail).length = _
    change tail.length = _ at ih
    rw [List.length_append,head.count,ih,List.filter_cons]
    cases c.observes with
    | false => exact Nat.zero_add _
    | true => exact Nat.add_comm 1 _

def Program.run (p : Program) (helper : Helpers) : Option Action :=
  execute {helpers := helper} p.commands

def Program.check (p : Program) (helper : Helpers) : Bool :=
  p.commands.any Command.observes && (p.run helper).isSome

def Program.Success (p : Program) (helper : Helpers) : Prop :=
  p.commands.any Command.observes = true ∧
  ∃ es t, Ran {helpers := helper} p.commands (es,t) ∧
    es.length = (p.commands.filter Command.observes).length

theorem check_iff {p : Program} {helper} :
    p.check helper = true ↔ p.Success helper := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · intro ok
    cases hit : p.run helper with
    | none => rw [hit] at ok; cases ok.2
    | some out =>
      obtain ⟨es,t⟩ := out
      have ran := execute_iff.mp hit
      exact ⟨ok.1,es,t,ran,ran.count⟩
  · rintro ⟨seen,es,t,ran,_⟩
    exact ⟨seen,by rw [Program.run,execute_iff.mpr ran]; rfl⟩

def Pass (helper : Helpers) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success helper

theorem pass {helper} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check helper = true) (strict : Bool) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp ok⟩
end JsProof.Test262.GeneratorMeta
