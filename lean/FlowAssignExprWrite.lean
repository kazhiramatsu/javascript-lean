import FlowAssignExprWriteSet

/-!
A strict assignment script checks an immediate value, a read-back,
a caught TypeError, or both the error and the resulting property. The
read-back is a fresh [[Get]] in the post-assignment world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundWriteComposition
open Values Objects CompoundWrite
open GeneratorMeta (V flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions)
open Flow (Runs)
open Flow.ObjectEffect (normal inspect require prepare lift next)
open ObjectBox (World State)
variable {p : CompoundWrite.Program} {h t : World} {b : Branch} {old v : V}

variable {sys : Runtime} {strict : Bool} {e : Expect}

def check (p : CompoundWrite.Program) (v : V) : Code Unit :=
  normal (getValue p) fun got => require (decide (got = v))

theorem read_back_iff : Runs sys (check p v) h () t ↔
    Get call h target p.key obj h.nodes.length (.normal v,t) := by
  rw [check,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨_,_,get,test⟩
    obtain ⟨same,rfl⟩ := Flow.ObjectEffect.require_iff.mp test
    cases of_decide_eq_true same
    exact get_iff.mp get
  · intro hit
    exact ⟨_,_,get_iff.mpr hit,Flow.ObjectEffect.require_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def observe (p : CompoundWrite.Program) : Branch → Expect → Code Unit
  | .skipped old,.immediate v => require (decide (old = v))
  | .skipped _,.sideEffect v | .rejected,.throws (some v) => check p v
  | .rejected,.throws none => .done ()
  | _,_ => .blocked "unmatched write observation"

theorem observe_iff : Runs sys (observe p b e) h () t ↔ Verified p h b e t := by
  constructor
  · intro ran
    cases b with
    | skipped old =>
      cases e with
      | immediate v =>
        obtain ⟨eq,rfl⟩ := Flow.ObjectEffect.require_iff.mp ran
        cases of_decide_eq_true eq
        exact .immediate
      | sideEffect => exact .side (read_back_iff.mp ran)
      | throws => cases ran
    | rejected =>
      cases e with
      | throws option =>
        cases option with
        | none => cases ran; exact .typeError
        | some => exact .caught (read_back_iff.mp ran)
      | _ => cases ran
  · intro ok
    cases ok with
    | immediate => exact Flow.ObjectEffect.require_iff.mpr ⟨decide_eq_true rfl,rfl⟩
    | side get | caught get => exact read_back_iff.mpr get
    | typeError => exact .done

def scriptPlan (p : CompoundWrite.Program) : Code Unit :=
  (prepare fun _ => p.setup.prepare).bind fun _ =>
    (update p).bind fun branch => observe p branch p.expected

def File (p : CompoundWrite.Program) (t : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (scriptPlan p) ObjectBox.initial)
    (Flow.VM.start (.done ()) t)

theorem file_iff : File p t ↔ Passed p t := by
  rw [File,Flow.VM.execution_iff,scriptPlan,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,init,rest⟩
    obtain ⟨_,_,ran,seen⟩ := Runs.bind_iff.mp rest
    have reached := update_iff.mp ran
    exact ⟨_,_,_,Flow.ObjectEffect.prepare_iff.mp init,reached,reached.executed,
      observe_iff.mp seen⟩
  · rintro ⟨_,_,_,init,reached,_,seen⟩
    exact ⟨(),_,Flow.ObjectEffect.prepare_iff.mpr init,
      Runs.bind_iff.mpr ⟨_,_,update_iff.mpr reached,observe_iff.mpr seen⟩⟩

theorem final_iff : File p t ↔ p.run = some t :=
  file_iff.trans CompoundWrite.run_iff.symm

theorem check_iff : p.check = true ↔ ∃ h, File p h :=
  CompoundWrite.check_iff.trans (exists_congr fun _ => file_iff.symm)

def Pass (strict : Bool) (effective : String) : Prop :=
  strict = true ∧ ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File p h

theorem pass_iff {effective : String} :
    Pass strict effective ↔ CompoundWrite.Pass strict effective :=
  and_congr_right fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens} {p : CompoundWrite.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) : Pass true (script true src) :=
  pass_iff.mpr (CompoundWrite.pass bind comment lex read checked)

end JsProof.Test262.CompoundWriteComposition
