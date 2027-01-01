import FlowBoundMethods
import FlowSeries
import Test262BoundIntrinsic

/-! A named intrinsic is the recipient of the bound call request.
The action list observes its result in order and keeps every array
mutation. For Date the same file proof must work for every clock text. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundBuiltins
open BoundIntrinsic
open DescriptorScripts (V)
open Flow.BoundMethods (Apply)
open Flow.ObjectEffect (require require_iff inspect inspect_iff prepare prepare_iff)
open Objects.Assign (bind_some_iff)
open Values (Text)

abbrev Input := BoundIntrinsic.Program
abbrev Code (A : Type) := Flow.Plan ObjectBox.World Apply (Objects.Completion V) A
abbrev System := Flow.System ObjectBox.World Apply (Objects.Completion V)

def probe (read : ObjectBox.World → Option A) (test : A → Bool) : Code Unit :=
  .read fun h =>
    match read h with
    | none => .blocked "missing intrinsic observation"
    | some v => require (test v)

def action (v : V) : BoundIntrinsic.Action → Code Unit
  | .same x => require (Test262.Properties.same v (.primitive x))
  | .loose x => probe (fun h => ObjectBox.loose h v (.primitive x)) id
  | .typeOf x => inspect (fun h => Test262.Properties.same (ObjectBox.typeof h v) (.primitive x))
  | .put k x => prepare (fun h => write v h k x)
  | .read k x => probe (fun h => field v h k) (fun y => Test262.Properties.same y (.primitive x))

def expand (clock : Text) (p : Input) :=
  Flow.BoundMethods.dispatch (BoundIntrinsic.dispatch clock p.builtin)

def program (p : Input) : Code Unit :=
  Flow.ObjectEffect.normal
    (Flow.BoundMethods.invoke (frame p) .undef (p.actual.map Objects.Value.primitive))
    fun v => Flow.Series.compile (action v) p.actions

def Executes (clock : Text) (p : Input) (t : ObjectBox.World) :=
  Flow.VM.Trace (expand clock p) (Flow.VM.start (program p) (installed p).2)
    (Flow.VM.start (.done ()) t)

variable {sys : System} {h t : ObjectBox.World} {v : V} {clock : Text} {p : Input}
  {a : BoundIntrinsic.Action} {xs : List BoundIntrinsic.Action}

theorem require_true {b : Bool} :
    Flow.Runs sys (require b) h () t ↔ (do guard b; some h) = some t := by
  rw [require_iff,DescriptorScripts.guard_then,Option.some.injEq]

theorem probe_iff {read : ObjectBox.World → Option A} {test : A → Bool} :
    Flow.Runs sys (probe read test) h () t ↔
      (do let x ← read h; guard (test x); return h) = some t := by
  rw [probe,Flow.Runs.read_iff]
  cases read h with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some => exact require_true

theorem action_iff :
    Flow.Runs sys (action v a) h () t ↔ BoundIntrinsic.step v h a = some t := by
  cases a with
  | same => exact require_true
  | loose => exact probe_iff
  | typeOf => exact Flow.Runs.read_iff.trans require_true
  | put => exact prepare_iff
  | read => exact probe_iff

theorem sequence_iff :
    Flow.Runs sys (Flow.Series.compile (action v) xs) h () t ↔ BoundIntrinsic.Steps v h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => (by cases eq; exact .nil),fun ran => by cases ran; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,first,rest⟩; exact .more (action_iff.mp first) (ih.mp rest)
    · intro done
      cases done with
      | more first rest => exact ⟨_,action_iff.mpr first,ih.mpr rest⟩

theorem execution_iff : Executes clock p t ↔ Executed clock p t := by
  rw [Executes,Flow.VM.execution_iff,program,Flow.ObjectEffect.normal_iff,Executed]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr (Flow.BoundMethods.call_iff.trans invoked_iff) sequence_iff

def Accepted (helper : Bool) (ps : List Input) :=
  ∃ p, ps = [p] ∧ (!helper && permitted p) = true ∧ ∃ t, ∀ clock, Executes clock p t

theorem accepted_iff {helper : Bool} {ps : List Input} :
    Accepted helper ps ↔ BoundIntrinsic.Verified helper ps := by
  apply exists_congr
  intro p
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun t => ?_
  exact ⟨fun h clock => execution_iff.mp (h clock),fun h clock => execution_iff.mpr (h clock)⟩

def Pass (helper strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ intact ts = true ∧
    reader (ts.map Lex.Token.kind) = some p ∧ Accepted helper p

theorem pass_iff {helper strict src} :
    Pass helper strict src ↔ BoundIntrinsic.Pass helper strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => accepted_iff

end JsProof.Test262.BoundBuiltins
