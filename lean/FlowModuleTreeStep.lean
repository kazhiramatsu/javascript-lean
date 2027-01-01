import FlowModuleTreeOperand

/-! A continuation is a plan for the remaining synchronous instructions.
Only the step branch can reach it immediately. The paused branch already
registered the remainder with the promise. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleTreeComposition
open ModuleTree (Context Graph World Reaction Job Frame Write Input Instr Source)
open ModuleAsync (V Outcome normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq sequence resume modify_eq)


def emit (ctx : Context) (f : Frame) (x : String) (waits : Bool) (rhs : Input)
    (next : Command) : Command :=
  (operand ctx.db f.owner rhs).bind fun v =>
    if waits then pause f v (.initialize x)
    else (changeSlot fun s => ModuleTree.initializeSlot s ⟨f.owner.name,x⟩ v).bind fun _ => next

def resumeAt (next : Command) : ModuleTree.Next → Option World
  | .step s => store next s
  | .paused s => some s

theorem emit_eq (ctx : Context) (f : Frame) (x : String) (waits : Bool) (rhs : Input)
    (next : Command) (s : World) :
    store (emit ctx f x waits rhs next) s =
      (ModuleTree.publish ctx s f x waits rhs >>= resumeAt next) := by
  rw [emit,store_bind,operand_eq,ModuleTree.publish]
  cases ModuleTree.operand ctx.db f.owner s rhs with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases waits with
    | true =>
      rw [ite_eq_left (Eq.refl true)]
      rw [pause_eq]
      cases ModuleTree.pause p.2 f p.1 (.initialize x) <;> rfl
    | false =>
      rw [ite_eq_right (by decide : false ≠ true)]
      rw [store_then,changeSlot,update_eq]
      cases ModuleTree.initializeSlot p.2 ⟨f.owner.name,x⟩ p.1 <;> rfl

def perform (ctx : Context) (f : Frame) (next : Command) : Instr → Command
  | .declare _ none | .unreachable _ => next
  | .declare x (some v) =>
    (changeSlot fun s => ModuleTree.assign s ⟨f.owner.name,x⟩ (.scalar v)).bind fun _ => next
  | .publish x waits op => emit ctx f x waits op next
  | .global x v => .read fun s => .write (ModuleTree.globalWrite s x v) next
  | .capture x => (changeSlot fun s => ModuleTree.snapshot s f.owner.name x).bind fun _ => next
  | .suspend rhs => (operand ctx.db f.owner rhs).bind fun v => pause f v .ignore
  | .expect q => .read fun s => fetch (ModuleTree.query ctx.db f.owner s q) fun ok =>
      .write (ModuleTree.checkValue s ok) next
  | .awaited x e => .read fun s =>
      fetch (ModuleTree.fetch ctx.db f.owner s x) fun v => pause f v (.assertion e)
  | .handle x y => .read fun s =>
      fetch (ModuleTree.fetch ctx.db f.owner s x) fun v => pause f v (.caught y)
  | .change x v => (change f.owner x v).bind fun _ => next
  | .later x v => insist (f.owner.name == ctx.root.name) <|
      (later ctx.db f.owner x v).bind fun _ => next
  | .done => insist (f.owner.name == ctx.root.name) <|
      .read fun s => .write (ModuleTree.report s false) next

private theorem paused (f : Frame) (k : Write) (v : V) (s : World) (next : Command) :
    store (pause f v k) s =
      ((do return ModuleTree.Next.paused (← ModuleTree.pause s f v k)) >>= resumeAt next) := by
  rw [pause_eq]
  cases ModuleTree.pause s f v k <;> rfl

theorem perform_eq (ctx : Context) (f : Frame) (next : Command) (i : Instr) (s : World) :
    store (perform ctx f next i) s =
      (ModuleTree.applyInstr ctx s f i >>= resumeAt next) := by
  cases i with
  | unreachable | global => rfl
  | declare x op =>
    cases op with
    | none => rfl
    | some v =>
      rw [perform,store_then,changeSlot,update_eq,ModuleTree.applyInstr]
      cases ModuleTree.assign s ⟨f.owner.name,x⟩ (.scalar v) <;> rfl
  | publish => exact emit_eq _ _ _ _ _ _ _
  | capture x =>
    rw [perform,store_then,changeSlot,update_eq,ModuleTree.applyInstr]
    cases ModuleTree.snapshot s f.owner.name x <;> rfl
  | «suspend» rhs =>
    rw [perform,store_bind,operand_eq,ModuleTree.applyInstr]
    cases ModuleTree.operand ctx.db f.owner s rhs with
    | none => rfl
    | some p => exact paused f .ignore p.1 p.2 next
  | expect q =>
    rw [perform,store_read,store_fetch,ModuleTree.applyInstr]
    cases ModuleTree.query ctx.db f.owner s q <;> rfl
  | awaited x e =>
    rw [perform,store_read,store_fetch,ModuleTree.applyInstr]
    cases ModuleTree.fetch ctx.db f.owner s x with
    | none => rfl
    | some v => exact paused f (.assertion e) v s next
  | handle x y =>
    rw [perform,store_read,store_fetch,ModuleTree.applyInstr]
    cases ModuleTree.fetch ctx.db f.owner s x with
    | none => rfl
    | some v => exact paused f (.caught y) v s next
  | change x v =>
    rw [perform,store_then,change_eq,ModuleTree.applyInstr]
    cases ModuleTree.change s f.owner x v <;> rfl
  | later x v =>
    rw [perform,store_test,store_then,later_eq,ModuleTree.applyInstr]
    cases f.owner.name == ctx.root.name <;> cases ModuleTree.later ctx.db s f.owner x v <;> rfl
  | done =>
    rw [perform,store_test,ModuleTree.applyInstr]
    cases f.owner.name == ctx.root.name <;> rfl

end JsProof.Test262.ModuleTreeComposition
