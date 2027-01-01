import FlowClassCopyTest
import FlowRun
import Test262Copy

/-! A whole literal, all callbacks and the assertions share a heap.
    The helper profile and allowed source form remain static conditions.
    The returned count comes from the callback's increment statement. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CopyScripts.CopyFlow
open Values (Text Number)
open Objects (Key ObjectId Descriptor Object)
open Flow (Runs)
open Flow.Linear (effect machine expansion sequence runs_iff effect_of_implements)

variable {h t : Realm} {i : ObjectId}
variable {s : Statement} {n : Nat} {profile : Profile}

def inspect (id : ObjectId) (body : List Test) : Command Unit :=
  .read fun s => .write (remember s "obj" id) (tests body)

theorem inspected {body} :
    Runs machine (inspect i body) h () t ↔ Checked (remember h "obj" i) body t := by
  rw [inspect,Runs.read_iff,Runs.write_iff,tests_iff]

def execute (stmt : Statement) : Command Unit :=
  (prepare stmt.setup).bind fun _ =>
    (literal stmt.entries).bind fun id => inspect id stmt.body

theorem run_iff : Runs machine (execute s) initial () t ↔ Evaluates s t := by
  rw [execute,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,setup,more⟩
    obtain ⟨_,_,made,tail⟩ := Runs.bind_iff.mp more
    exact ⟨_,_,_,prepare_iff.mp setup,builds.mp made,inspected.mp tail⟩
  · rintro ⟨_,_,_,setup,made,tail⟩
    exact ⟨(),_,prepare_iff.mpr setup,Runs.bind_iff.mpr
      ⟨_,_,builds.mpr made,inspected.mpr tail⟩⟩

def compile (s : Statement) : Command Nat :=
  (execute s).bind fun _ => .done (0 + s.bump)

def Execution (s : Statement) (t : Realm) (n : Nat) :=
  Flow.VM.Trace expansion (Flow.VM.start (compile s) initial)
    (Flow.VM.start (.done n) t)

theorem execution_iff : Execution s t n ↔ Evaluates s t ∧ 0+s.bump = n := by
  rw [Execution,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,ran,last⟩
    cases last
    exact ⟨run_iff.mp ran,rfl⟩
  · rintro ⟨ran,rfl⟩
    exact ⟨(),_,run_iff.mpr ran,.done ..⟩

theorem unique {m} (left : Execution s h n) (right : Execution s t m) : n = m ∧ h = t :=
  (Flow.VM.execution_iff.mp left).deterministic (Flow.VM.execution_iff.mp right)

def Valid (profile : Profile) (s : Statement) : Prop :=
  helpers profile s.body = true ∧ accepts s.form = true ∧
    ∃ final, Execution s final s.expected

theorem valid_iff : Valid profile s ↔ Successful profile s := by
  constructor
  · rintro ⟨helper,form,_,ran⟩
    obtain ⟨done,count⟩ := execution_iff.mp ran
    exact ⟨helper,form,⟨_,done⟩,count⟩
  · rintro ⟨helper,form,⟨_,done⟩,count⟩
    exact ⟨helper,form,_,execution_iff.mpr ⟨done,count⟩⟩

theorem checked_iff : s.check profile = true ↔ Valid profile s :=
  (successful_iff profile s).trans valid_iff.symm

def Pass (profile : Profile) (strict : Bool) (src : String) :=
  ∃ ts stmt, LexedWith lexAll strict src ts ∧ parse ts = some [stmt] ∧ Valid profile stmt

theorem pass_iff {strict src} : Pass profile strict src ↔ CopyScripts.Pass profile strict src := by
  constructor
  · rintro ⟨_,stmt,lexed,parsed,ran⟩
    exact ⟨_,_,lexed,parsed,(by intro h;cases h),stmt,rfl,valid_iff.mp ran⟩
  · rintro ⟨_,_,lexed,parsed,_,stmt,rfl,done⟩
    exact ⟨_,stmt,lexed,parsed,valid_iff.mpr done⟩

end JsProof.Test262.CopyScripts.CopyFlow
