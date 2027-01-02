import Test262WithScopeBindings
import FlowLinear

/-!
One source transition runs a plan on the actual lexical store. The
result contains the complete continuation stack and control register.
A failed operand blocks the instruction before its continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeComposition
open WithScope
open GeneratorMeta (V str flag)
open Objects (ObjectId)
open Flow.Linear (Code effect fetch)
variable {s t : World} {m n : Machine} {k : Stack} {ctx : Context}
  {i : ObjectId} {v : V} {x : String} {r : Reference} {frame : Record}

abbrev Task := Code World (Stack × Control)
def outcome (p : Task) (s : World) : Next :=
  (effect p s).map fun ((k,c),t) => ⟨t,k,c⟩

variable {A : Type}
def query (x : World → Option A) (next : A → Task) : Task :=
  .read fun s => fetch (x s) next

def put (x : World → Option World) (next : Task) : Task :=
  .read fun s => fetch (x s) fun t => .write t next

def modify (x : World → World) (next : Task) : Task :=
  .read fun s => .write (x s) next

def receive (x : World → Option (A × World)) (next : A → Task) : Task :=
  .read fun s => fetch (x s) fun (a,t) => .write t (next a)

def emit (k : Stack) (e : Exit) : Task := .done (k,.signal e)
def enterStmt (k : Stack) (ctx : Context) (stmt : Stmt) : Task := .done (k,.run ctx stmt)

theorem read_eq (f : World → Task) : outcome (.read f) s = outcome (f s) s := rfl
theorem write_eq (p : Task) : outcome (.write t p) s = outcome p t := rfl
theorem fetch_eq (x : Option A) (next : A → Task) :
    outcome (fetch x next) s = (x >>= fun a => outcome (next a) s) := by
  cases x <;> rfl

theorem query_eq (x : World → Option A) (next : A → Task) :
    outcome (query x next) s = (x s >>= fun a => outcome (next a) s) :=
  fetch_eq _ _

theorem put_eq (x : World → Option World) (next : Task) :
    outcome (put x next) s = (x s >>= fun t => outcome next t) :=
  fetch_eq (x s) (fun t => .write t next) (s := s)

theorem modify_eq (x : World → World) (next : Task) :
    outcome (modify x next) s = outcome next (x s) := rfl

theorem receive_eq (x : World → Option (A × World)) (next : A → Task) :
    outcome (receive x next) s = (x s >>= fun (a,t) => outcome (next a) t) :=
  fetch_eq (x s) (fun (a,t) => .write t (next a)) (s := s)

theorem emit_eq (e : Exit) : outcome (emit k e) s = deliver s k e := rfl
theorem enter_eq (b : Stmt) : outcome (enterStmt k ctx b) s = beginStmt s k ctx b := rfl

theorem trace_iff {p : Task} {c : Control} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start p s) (Flow.VM.start (.done (k,c)) t) ↔
      outcome p s = some ⟨t,k,c⟩ := by
  rw [Flow.Linear.trace_iff,outcome]
  cases effect p s with
  | none => exact ⟨fun h => (by cases h),fun h => by cases h⟩
  | some pair =>
    rcases pair with ⟨⟨_,_⟩,_⟩
    constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.WithScopeComposition
