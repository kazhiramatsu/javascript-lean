import FlowSeries
import Test262ModuleLocal

/-!
The prepass reserves every declaration in the module environment.
Initializers read their right-hand side before updating a cell. A
comparison reads both operands in order from the same environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleLocals
open Test262 Test262.ModuleLocal
open Flow (Plan System)
abbrev Store := Objects.TopLevel.Env
variable {Q R : Type} {sys : System Store Q R} {s t : Store} {c : ModuleLocal.Stmt}
  {b : Bool} {x y : Objects.Value}

def change (f : Store → Option Store) : Plan Store Q R Unit :=
  .action (fun s => (f s).map (Prod.mk ())) "module binding update failed"

theorem change_iff {f : Store → Option Store} :
    Flow.Runs sys (change f) s () t ↔ f s = some t := by
  rw [change,Flow.Runs.action_iff]
  cases f s with
  | none => constructor <;> intro h <;> cases h
  | some u => constructor <;> intro h <;> cases h <;> rfl

def operand (expr : ModuleLocal.Expr) : Plan Store Q R Objects.Value :=
  .read fun s => match expr.eval s with
    | none => .blocked "unresolved module operand"
    | some v => .done v

theorem operand_iff {expr : ModuleLocal.Expr} :
    Flow.Runs sys (operand expr) s x t ↔ expr.eval s = some x ∧ s = t := by
  rw [operand,Flow.Runs.read_iff]
  cases h : expr.eval s with
  | none =>
    constructor
    · intro run; cases run
    · rintro ⟨bad,_⟩; cases bad
  | some v =>
    constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩; cases eq; exact .done

theorem agrees_iff : agrees b x y = true ↔ Satisfied b x y := by
  refine ⟨agreed,?_⟩
  intro h
  cases h with
  | scalar ok => exact (Harness.accepts_iff ..).mpr ok
  | identity ok =>
    apply decide_eq_true
    simpa only [Objects.Value.object.injEq] using ok
  | sym ok =>
    apply decide_eq_true
    simpa only [Objects.Value.symbol.injEq] using ok
  | left ok | right ok | symLeft ok | symRight ok | distinctLeft ok | distinctRight ok =>
    cases ok; rfl

def command : ModuleLocal.Stmt → Plan Store Q R Unit
  | .declare k x (some rhs) =>
    (operand rhs).bind fun v => change fun s => initializeOrAssign s x v k
  | .declare .variable _ none | .publish .. | .empty => .done ()
  | .declare .mutable x none => change fun s => s.initialize (key x) .undef
  | .declare .constant _ none => .blocked "missing const initializer"
  | .update x rhs =>
    (operand rhs).bind fun v => change fun s => s.assign .module (key x) v
  | .observe b left right =>
    (operand left).bind fun a => (operand right).bind fun v =>
      if agrees b a v then .done () else .blocked "module assertion failed"

theorem command_iff : Flow.Runs sys (command c) s () t ↔ ModuleLocal.Step s c t := by
  constructor
  · cases c with
    | declare k x rhs =>
      cases rhs with
      | none =>
        cases k with
        | «variable» => intro run; cases run; exact .var
        | «mutable» => intro run; exact .letEmpty (change_iff.mp run)
        | «constant» => intro run; cases run
      | some value =>
        intro run
        obtain ⟨v,u,read,set⟩ := Flow.Runs.bind_iff.mp run
        obtain ⟨eq,rfl⟩ := operand_iff.mp read
        exact .start eq (change_iff.mp set)
    | update x rhs =>
      intro run
      obtain ⟨v,u,read,set⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨eq,rfl⟩ := operand_iff.mp read
      exact .update eq (change_iff.mp set)
    | observe b left right =>
      intro run
      obtain ⟨l,u,one,more⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨r,v,two,last⟩ := Flow.Runs.bind_iff.mp more
      obtain ⟨x,rfl⟩ := operand_iff.mp one
      obtain ⟨y,rfl⟩ := operand_iff.mp two
      split at last
      next ok => cases last; exact .check x y (agreed ok)
      next => cases last
    | publish => intro run; cases run; exact .publish
    | empty => intro run; cases run; exact .empty
  · intro h
    cases h with
    | var | empty | publish => exact .done
    | letEmpty set => exact change_iff.mpr set
    | start val set | update val set =>
      exact Flow.Runs.bind_iff.mpr ⟨_,_,operand_iff.mpr ⟨val,rfl⟩,change_iff.mpr set⟩
    | check a v ok =>
      refine Flow.Runs.bind_iff.mpr ⟨_,_,operand_iff.mpr ⟨a,rfl⟩,
        Flow.Runs.bind_iff.mpr ⟨_,_,operand_iff.mpr ⟨v,rfl⟩,?_⟩⟩
      rw [ite_eq_left (agrees_iff.mpr ok)]
      exact .done

end JsProof.JSCert.Registered.ModuleLocals
