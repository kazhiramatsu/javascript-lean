import Test262CompoundPrivateRead
import Test262CompoundPrivateObserve

/-!
The complete class script installs the declared elements, constructs
the actual receiver and resolves the public method. The private update
must give the same outcome for every erased operation result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundPrivate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary)
open Classes (Memory Address Slot)

def Passed (p : Program) (t : HeapState) : Prop :=
  ∃ a h out, p.Installed a h ∧ p.evaluate a h = some out ∧
    (∀ possible, Objects.Compound.Executes (p.actions a possible) p.op h out) ∧
    p.verify a out = some t

variable {p : Program} {t : HeapState}

theorem run_iff : p.run = some t ↔ Passed p t := by
  rw [Program.run]
  constructor
  · intro ok
    obtain ⟨⟨a,h⟩,created,next⟩ := unpack ok
    obtain ⟨out,ran,seen⟩ := unpack next
    exact ⟨a,h,out,make_iff.mp created,ran,executed ran,seen⟩
  · rintro ⟨a,h,out,created,ran,_,seen⟩
    exact repack (make_iff.mpr created) (repack ran seen)

theorem Passed.short {message : Text} (accepted : Passed p t)
    (sentinel : p.arg = .forbidden message) :
    ∃ a h v u, p.Installed a h ∧ read h a = some (.normal v,u) ∧ p.op.skip v = true ∧
      (∀ possible, Objects.Compound.run (p.actions a possible) p.op h = some (.normal v,u)) ∧
      p.verify a (.normal v,u) = some t := by
  obtain ⟨a,h,out,created,ran,_,seen⟩ := accepted
  obtain ⟨v,u,get,yes,rfl⟩ := forbidden_skipped sentinel ran
  exact ⟨_,_,_,_,created,get,yes,all_results ran,seen⟩

theorem Passed.written {arg old expected savedValue : Datum}
    (accepted : Passed p t) (code : p.arg = .literal arg)
    (form : p.expect = .stored expected savedValue)
    {a : Address} {h u : HeapState}
    (installed : p.Installed a h) (got : read h a = some (.normal (.primitive old),u))
    (no : p.op.skip (.primitive old) = false) :
    ∃ w, operation u a (.primitive old) arg p.op = some (.known expected) ∧
      write p.member u a (.primitive expected) = some (.normal (),w) ∧
      savedField w a p.member = some (.normal (.primitive savedValue),t) := by
  obtain ⟨a',h',out,created,ran,_,seen⟩ := accepted
  have equal := Option.some.inj ((make_iff.mpr installed).symm.trans (make_iff.mpr created))
  cases equal
  obtain ⟨w,rfl,after⟩ := observed_field form seen
  obtain ⟨d,computed,eq,set⟩ := saved code no got ran
  cases eq
  exact ⟨w,computed,set,after⟩

theorem check_iff : p.check = true ↔ ∃ last, Passed p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok; cases ok
    | some => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩
end JsProof.Test262.CompoundPrivate
