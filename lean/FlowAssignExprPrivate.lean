import FlowAssignExprPrivateUpdate
import FlowAssignExprObserve

/-!
Check the original five outcome forms against the post-assignment heap.
The script trace can be decomposed into installation, one operation and
the observation. The operation is also a trace for every possible
primitive chosen for an unobservable arithmetic result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundPrivateComposition
open Values Objects CompoundPrivate
open GeneratorMeta (V flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions)
open Flow (Runs)
open Flow.ObjectEffect (normal inspect require prepare lift next)
open Classes (Address Memory)
variable {h t : HeapState} {p : CompoundPrivate.Program} {a : Address}
  {r : Objects.Completion V}

variable {sys : Runtime} {strict : Bool}
open Flow.AssignExpr (checkRead check_read_iff)

def observe (p : CompoundPrivate.Program) (a : Address)
    (r : Objects.Completion V) : Code Unit :=
  match p.expect,r with
  | .throws,.typeError => .done ()
  | .value d,.normal v => require (decide (v = .primitive d))
  | .stored d expected,.normal v =>
    checkRead (decide (v = .primitive d)) (fun h => savedField h a p.member)
      fun got => decide (got = .primitive expected)
  | .noSetter d,.normal v =>
    checkRead (decide (v = .primitive d)) (fun h => publicFlag h a)
      fun got => !Objects.Properties.truthy got
  | .identity,.normal v =>
    checkRead true (fun h => auxiliary h a "getPrivateMethodFunctionObject" "privateMethod")
      fun got => decide (v = got)
  | _,_ => .blocked "unexpected private assignment completion"

theorem unsupported {why : String} :
    Runs sys (.blocked why) h () t ↔ (none : Option HeapState) = some t :=
  ⟨fun impossible => (by cases impossible),fun impossible => by cases impossible⟩

theorem unchanged : Runs sys (.done ()) h () t ↔ some h = some t :=
  ⟨fun ok => by cases ok; rfl,fun ok => by cases ok; exact .done⟩

theorem require_iff {ready : Bool} :
    Runs sys (require ready) h () t ↔ (do guard ready; return h) = some t := by
  cases ready
  · exact unsupported
  · exact unchanged

theorem observe_iff : Runs sys (observe p a r) h () t ↔ p.verify a (r,h) = some t := by
  unfold observe Program.verify
  cases expect : p.expect <;> cases r <;>
    first
    | exact unsupported
    | exact unchanged
    | exact require_iff
    | dsimp only; rw [check_read_iff]
  next d expected v =>
    cases decide (v = .primitive d)
    · rfl
    · rcases savedField h a p.member with _|⟨_|_|_,_⟩ <;> rfl
  next d v =>
    cases decide (v = .primitive d)
    · rfl
    · rcases publicFlag h a with _|⟨_|_|_,_⟩ <;> rfl
  next v =>
    rcases auxiliary h a "getPrivateMethodFunctionObject" "privateMethod" with
      _|⟨_|_|_,_⟩ <;> rfl

def scriptPlan (p : CompoundPrivate.Program) : Code Unit :=
  (install p).bind fun a => (update p a).bind (observe p a)

def File (p : CompoundPrivate.Program) (t : HeapState) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (scriptPlan p) Classes.empty)
    (Flow.VM.start (.done ()) t)

theorem split_iff : File p t ↔
    ∃ a s r h, p.Installed a s ∧ Runs (Flow.plain expansion) (update p a) s r h ∧
      Runs (Flow.plain expansion) (observe p a r) h () t := by
  rw [File,Flow.VM.execution_iff,scriptPlan,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,init,tail⟩
    obtain ⟨_,_,ran,seen⟩ := Runs.bind_iff.mp tail
    exact ⟨_,_,_,_,install_iff.mp init,ran,seen⟩
  · rintro ⟨_,_,_,_,init,ran,seen⟩
    exact ⟨_,_,install_iff.mpr init,Runs.bind_iff.mpr ⟨_,_,ran,seen⟩⟩

theorem file_iff : File p t ↔ Passed p t := by
  rw [split_iff]
  constructor
  · rintro ⟨_,_,_,_,init,ran,seen⟩
    exact ⟨_,_,_,init,update_iff.mp ran,executed (update_iff.mp ran),observe_iff.mp seen⟩
  · rintro ⟨_,_,⟨_,_⟩,init,ran,_,seen⟩
    exact ⟨_,_,_,_,init,update_iff.mpr ran,observe_iff.mpr seen⟩

theorem final_iff : File p t ↔ p.run = some t :=
  file_iff.trans CompoundPrivate.run_iff.symm

theorem choices (ok : File p t) :
    ∃ a s r h, p.Installed a s ∧
      (∀ d, Flow.VM.Trace expansion
        (Flow.VM.start (Flow.AssignExpr.run (p.actions a d) p.op) s)
        (Flow.VM.start (.done r) h)) ∧ p.verify a (r,h) = some t := by
  obtain ⟨_,_,_,_,init,ran,seen⟩ := split_iff.mp ok
  exact ⟨_,_,_,_,init,all_choices ran,observe_iff.mp seen⟩

theorem check_iff : p.check = true ↔ ∃ h, File p h :=
  CompoundPrivate.check_iff.trans (exists_congr fun _ => file_iff.symm)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File p h

theorem pass_iff {effective : String} :
    Pass strict effective ↔ CompoundPrivate.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens} {p : CompoundPrivate.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (CompoundPrivate.pass bind comment lex read checked strict)

end JsProof.Test262.CompoundPrivateComposition
