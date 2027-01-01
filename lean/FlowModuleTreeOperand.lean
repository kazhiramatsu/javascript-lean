import FlowModuleTreeSlot
import Test262ModuleTreeExecute

/-! Object-free live binding operands are read from the current module
environment. Scheduled writes and observations remain distinct jobs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleTreeComposition
open ModuleTree (Context Graph World Reaction Job Frame Write Input Instr Source)
open ModuleAsync (V Outcome normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq sequence resume modify_eq)


def operand (db : Modules.Table) (src : Source) : Input → Task V
  | .value v => .done (.scalar v)
  | .resolved v => (started (.fulfilled (.scalar v))).bind fun id => .done (.promise id)
  | .rejected e => (started (.rejected (.scalar e))).bind fun id => .done (.promise id)
  | .variable x => .read fun s => fetch (ModuleTree.fetch db src s x) .done

theorem operand_eq (db : Modules.Table) (src : Source) (op : Input) (s : World) :
    effect (operand db src op) s = ModuleTree.operand db src s op := by
  cases op with
  | value => rfl
  | resolved v | rejected v => rw [operand,sequence,started_eq]; rfl
  | «variable» x =>
    rw [operand,effect,ModuleTree.operand]
    cases ModuleTree.fetch db src s x <;> rfl

def change (src : Source) (x : String) (v : Values.Datum) : Command :=
  insist (src.mutable x) <|
    (started normal).bind fun parent =>
      (attach parent (.change ⟨src.name,x⟩ v)).bind fun _ => .done ()

def later (db : Modules.Table) (src : Source) (x : String) (v : Values.Datum) : Command :=
  fetch (src.locate db x) fun ref =>
    (started normal).bind fun parent =>
      (attach parent (.later ref v)).bind fun child =>
        (attach child .report).bind fun _ => .done ()

theorem change_eq (src : Source) (x : String) (v : Values.Datum) (s : World) :
    store (change src x v) s = ModuleTree.change s src x v := by
  rw [change,store_test,store_bind,started_eq,ModuleTree.change]
  cases src.mutable x with
  | false => rfl
  | true =>
    cases ModuleTree.immediate s normal with
    | none => rfl
    | some p =>
      change store ((attach p.1 _).bind _) p.2 = _
      rw [store_bind,attach_eq]; rfl

theorem later_eq (db : Modules.Table) (src : Source) (x : String) (v : Values.Datum) (s : World) :
    store (later db src x v) s = ModuleTree.later db s src x v := by
  rw [later,store_fetch,ModuleTree.later]
  cases src.locate db x with
  | none => rfl
  | some ref =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_bind,started_eq]
    cases ModuleTree.immediate s normal with
    | none => rfl
    | some p =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [store_bind,attach_eq]
      cases ModuleTree.subscribe p.2 p.1 (.later ref v) with
      | none => rfl
      | some q =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [store_bind,attach_eq]; rfl

def write (src : Source) : Write → Outcome → Command
  | .ignore,.fulfilled _ | .caught _,.fulfilled _ => .done ()
  | .initialize x,.fulfilled v => changeSlot fun s => ModuleTree.initializeSlot s ⟨src.name,x⟩ v
  | .assertion expected,.fulfilled v => Flow.Linear.modify fun s =>
      ModuleTree.checkValue s (v.same (.scalar expected))
  | .caught x,.rejected v => insist (src.mutable x) <|
      changeSlot fun s => ModuleTree.assign s ⟨src.name,x⟩ v
  | _,_ => .blocked "unhandled module rejection"

theorem write_eq (src : Source) (k : Write) (r : Outcome) (s : World) :
    store (write src k r) s = ModuleTree.write s src k r := by
  cases k <;> cases r <;> first
    | rfl
    | rw [write,changeSlot,update_eq]; rfl
    | rw [write,store_test,changeSlot,update_eq]; rfl

end JsProof.Test262.ModuleTreeComposition
