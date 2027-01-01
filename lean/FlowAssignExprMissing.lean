import FlowAssignExprMissingFault

/-!
Direct tests and eval use the same operational fragment after the
original inner-source reader has accepted. The exception observation
uses the heap and thrown value actually returned by the assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundMissingComposition
open Values Objects CompoundMissing
open GeneratorMeta (V flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions)
open Flow (Runs)
open Flow.ObjectEffect (normal inspect require prepare lift next)
open ObjectBox (World State)
open Objects.Compound.Env (Record)
open CompoundEnv (initial referenceError)
variable {strict : Bool} {h t : World} {f : Fault} {test : CompoundMissing.Test}
  {r : Objects.Completion V} {p : CompoundMissing.Program}

variable {sys : Runtime}

def caught (assertion : Assertion) : Objects.Completion V → Code Unit
  | .throwValue e => inspect fun h => observe h e assertion
  | _ => .blocked "expected abrupt ReferenceError"

def scriptPlan (strict : Bool) (p : CompoundMissing.Program) : Code Unit :=
  match p.materialize with
  | none => .blocked "invalid nested source"
  | some test =>
    (require test.fault.valid).bind fun _ =>
      .write test.fault.start
        ((fault strict test.fault).bind (caught test.assertion))

def File (strict : Bool) (p : CompoundMissing.Program) (t : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (scriptPlan strict p) initial)
    (Flow.VM.start (.done ()) t)

theorem thrown_iff {e : V} :
    Runs sys (fault strict f) f.start (.throwValue e) t ↔ f.Demanded ∧
      e = (referenceError f.start).1 ∧ t = (referenceError f.start).2 := by
  rw [run_iff]
  constructor
  · intro ok
    have need : f.Demanded := by
      cases form : f with
      | lhs => exact True.intro
      | rhs x old op y =>
        cases skip : op.skip old with
        | false => exact skip
        | true => rw [form,rhs_skipped skip] at ok; cases ok
    have same := Option.some.inj (ok.symm.trans (exact_iff.mpr need))
    exact ⟨need,by cases same; rfl,by cases same; rfl⟩
  · rintro ⟨need,rfl,rfl⟩; exact exact_iff.mpr need

theorem final_iff : File strict p t ↔
    ∃ test, p.materialize = some test ∧ test.fault.valid = true ∧ test.fault.Demanded ∧
      t = (referenceError test.fault.start).2 ∧
      observe t (referenceError test.fault.start).1 test.assertion = true := by
  rw [File,Flow.VM.execution_iff,scriptPlan]
  cases got : p.materialize with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some test =>
    dsimp only
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,valid,rest⟩
      obtain ⟨r,_,ran,caught⟩ := Runs.bind_iff.mp (Runs.write_iff.mp rest)
      cases r with
      | throwValue e =>
        obtain ⟨need,rfl,rfl⟩ := thrown_iff.mp ran
        obtain ⟨seen,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp caught
        exact ⟨_,rfl,(Flow.ObjectEffect.require_iff.mp valid).1,need,rfl,seen⟩
      | _ => cases caught
    · rintro ⟨_,eq,valid,need,rfl,seen⟩
      cases eq
      exact ⟨(),_,Flow.ObjectEffect.require_iff.mpr ⟨valid,rfl⟩,.write
        (Runs.bind_iff.mpr ⟨_,_,demanded_iff.mpr need,
          Flow.ObjectEffect.inspect_iff.mpr ⟨seen,rfl⟩⟩)⟩

theorem file_iff : (∃ t, File strict p t) ↔ Passed strict p := by
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨_,got,valid,need,rfl,seen⟩ := final_iff.mp ok
    exact ⟨_,got,valid,need,Objects.Compound.run_iff.mp (exact_iff.mpr need),seen⟩
  · rintro ⟨_,got,valid,need,_,seen⟩
    exact ⟨_,final_iff.mpr ⟨_,got,valid,need,rfl,seen⟩⟩

theorem check_iff : p.check strict = true ↔ ∃ t, File strict p t :=
  CompoundMissing.check_iff.trans file_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ ∃ h, File strict p h

theorem pass_iff {effective : String} :
    Pass strict effective ↔ CompoundMissing.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens} {p : CompoundMissing.Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) :=
  pass_iff.mpr (CompoundMissing.pass bind comment lex read checked)

theorem passBoth {src header body : String} {ts : Tokens} {p : CompoundMissing.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (CompoundMissing.passBoth bind comment lex read checked mode)

end JsProof.Test262.CompoundMissingComposition
