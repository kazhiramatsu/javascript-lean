import FlowFrameExpression

/-! Top-level statements compose the same request machine with the
local store. An assertion compares both results after evaluating the
right expression in the left expression's post-state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FrameComposition
open FrameScripts hiding Flow Runs
open Flow.Linear (Code effect sequence fetch insist require lookup_eq continue_eq)
open Objects.ArrayCallback (Invocation Event boolean truth)
open Flow.Linear (ask ask_eq)
open Flow.Callback.Entry (Account Change includeHeap)
open Flow.Linear (store store_read store_write store_require store_lookup)
open Objects (ObjectId Key)

def inspect {A : Type} (probe : Realm → Option A) (k : A → MachineCode Unit) :
    MachineCode Unit :=
  .read fun s => match probe s.heap with
    | some x => k x
    | none => .blocked "frame declaration or property"

theorem inspect_exact {A : Type} {probe : Realm → Option A} {k : A → MachineCode Unit}
    {f : A → Option Realm} {h : Realm} {strict : Bool}
    (next : ∀ x, Change (run strict) h (k x) (f x)) :
    Change (run strict) h (inspect probe k) (probe h >>= f) := by
  intro log t
  have before : ∀ seen, Flow.Runs (Flow.Callback.Entry.machine (run strict))
      (inspect probe k) ⟨h,log⟩ () ⟨t,seen⟩ ↔
    Flow.Runs (Flow.Callback.Entry.machine (run strict))
      (match probe h with
       | some x => k x
       | none => .blocked "frame declaration or property") ⟨h,log⟩ () ⟨t,seen⟩ :=
    fun _ => Flow.Runs.read_iff
  rw [exists_congr before]
  cases probe h with
  | some x => exact next x log t
  | none => exact Change.blocked _ log t

def statement (strict : Bool) (fs : Table) : Statement → MachineCode Unit
  | .declaration .. | .constructor => .done ()
  | .bind fresh name expr =>
    inspect (fun h => guard (fresh || (FrameScripts.lookup h name).isSome)) fun _ =>
      (expression strict fs expr).bind fun v =>
        includeHeap (.read fun t => .write (bindName t name v) (.done ()))
  | .uninitialized name => includeHeap <| .read fun h =>
    if (FrameScripts.lookup h name).isSome then .done ()
    else .write (bindName h name .undef) (.done ())
  | .write holder prop expr =>
    (includeHeap (input holder)).bind fun
    | .object i => inspect (fun h => prop.eval (project h)) fun k =>
      (expression strict fs expr).bind fun v => includeHeap (change i k v)
    | _ => .blocked "property assignment base"
  | .skip c => (invoke strict fs c).bind fun
    | .normal _ => .done ()
    | _ => .blocked "unexpected abrupt callback"
  | .same neg left right =>
    (expression strict fs left).bind fun a =>
      (expression strict fs right).bind fun b =>
        if ArrayScripts.same neg a b then .done () else .blocked "comparison"
  | .truth expr => (expression strict fs expr).bind fun
    | .primitive (.flag true) => .done ()
    | _ => .blocked "truth assertion"

theorem statement_exact (strict : Bool) (fs : Table) (h : Realm) (s : Statement) :
    Change (run strict) h (statement strict fs s) (FrameScripts.step strict fs h s) := by
  cases s with
  | declaration | constructor => exact Change.pure
  | uninitialized name =>
    rw [statement,FrameScripts.step]
    apply Change.localStep
    rw [store_read]
    cases (FrameScripts.lookup h name).isSome <;> rfl
  | bind =>
    rw [statement,FrameScripts.step]
    apply inspect_exact; intro
    apply Account.thenDo (expression_exact _ _ _ _)
    intro v t; exact Change.localStep rfl
  | write =>
    rw [statement,FrameScripts.step]
    apply Account.thenDo (Account.localStep (input_eq _ _))
    intro v t
    cases v with
    | object =>
      apply inspect_exact; intro
      apply Account.thenDo (expression_exact _ _ _ _)
      intro v t; exact Change.localStep (change_eq _ _ _ _)
    | _ => exact Change.blocked _
  | skip =>
    rw [statement,FrameScripts.step]
    apply Account.thenDo (invoke_exact _ _ _ _)
    intro result t
    cases result with
    | normal => exact Change.pure
    | _ => exact Change.blocked _
  | same neg left right =>
    rw [statement,FrameScripts.step]
    apply Account.thenDo (expression_exact _ _ _ _)
    intro x u
    apply Account.thenDo (expression_exact _ _ _ _)
    intro y t
    dsimp only
    cases ArrayScripts.same neg x y with
    | true => exact Change.pure
    | false => exact Change.blocked _
  | truth =>
    rw [statement,FrameScripts.step]
    apply Account.thenDo (expression_exact _ _ _ _)
    intro x t
    cases x with
    | primitive d =>
      cases d with
      | flag b =>
        cases b with
        | true => exact Change.pure
        | false => exact Change.blocked _
      | _ => exact Change.blocked _
    | _ => exact Change.blocked _

theorem statement_iff {strict : Bool} {fs : Table} {h t : Realm}
    {s : Statement} (log : List Event) :
    (∃ seen, Flow.Runs (Flow.Callback.Entry.machine (run strict))
      (statement strict fs s) ⟨h,log⟩ () ⟨t,seen⟩) ↔ Performs strict fs h s t :=
  (statement_exact _ _ _ _ log t).trans (step_iff ..)

end JsProof.Test262.FrameComposition
