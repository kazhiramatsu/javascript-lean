import FlowTryLoopPath
import Test262TryLoopSemantics

/-!
The first matching binding wins. Parameters and global writes have
separate lookup lists. Checked assignments read the old integer,
validate the exact arithmetic and publish just one new version.
Post-increment returns the old value even when its result is ignored.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryLoopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open TryFlowComposition (Block Implements)
open TryLoop (Loop Next carry discharge)
open TryLoop (Store Scope Slot Simple Stmt Comparison)
abbrev Atom := TryLoop.Value
variable {s t : Store} {scope : Scope} {v : Atom} {r : TryFlow.Result Atom}
  {key : Slot} {op : TryLoop.Op} {z : Int} {p : Stmt}

def seek {K : Type} [DecidableEq K] (k : K) : List (K × Atom) → Code Store Atom
  | [] => .blocked "missing name"
  | (name,value)::tail => if k = name then .done value else .read fun _ => seek k tail

theorem seek_eq {K : Type} [DecidableEq K] (k : K) (xs : List (K × Atom)) (s : Store) :
    effect (seek k xs) s = (TryLoop.lookup k xs).map fun v => (v,s) := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨name,v⟩ := pair
    rw [seek,TryLoop.lookup]
    by_cases eq : k = name
    · rw [ite_eq_left eq,ite_eq_left eq];rfl
    · rw [ite_eq_right eq,ite_eq_right eq]; exact ih

def load (scope : Scope) : TryLoop.Ref → Code Store Atom
  | .global k => .read fun s => seek k s.writes
  | .localName k => seek k scope

theorem load_eq (scope ref s) :
    effect (load scope ref) s = (TryLoop.Ref.read scope s ref).map fun x => (x,s) := by
  cases ref with
  | global k => exact seek_eq k s.writes s
  | localName k => exact seek_eq k scope s

def operand (scope : Scope) : TryLoop.Operand → Code Store Atom
  | .literal v => .done v
  | .read ref => load scope ref

theorem operand_eq (scope o s) :
    effect (operand scope o) s = (TryLoop.Operand.evaluate scope s o).map fun x => (x,s) := by
  cases o with
  | literal => rfl
  | read r => exact load_eq scope r s

def integer (k : Slot) : Code Store Int :=
  (load [] (.global k)).bind fun
    | .integer n => .done n
    | _ => .blocked "integer required"

theorem integer_eq (k s) :
    effect (integer k) s = (Store.integer s k).map fun n => (n,s) := by
  rw [integer,sequence,load_eq,TryLoop.Ref.read,Store.integer]
  cases s.get k with
  | none => rfl
  | some v => cases v <;> rfl

def put (k : Slot) (v : Atom) : Code Store Unit :=
  .read fun s => .write (s.put k v) (.done ())

def assign (k : Slot) (op : TryLoop.Op) (x : Int) : Block Store Atom :=
  (integer k).bind fun n => insist (TryLoop.checked op n x) <|
    let value := op.value n x
    (put k (.integer value)).bind fun _ =>
      .done (.normal (some (.integer (if op = .inc then n else value))))

theorem assign_eq (k op x s) : effect (assign k op x) s = TryLoop.assign k op x s := by
  rw [assign,sequence,integer_eq,TryLoop.assign]
  cases s.integer k with
  | none => rfl
  | some n =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [test]; rfl

theorem accurate (run : Trace (assign key op z) s r t) :
    ∃ n, s.integer key = some n ∧ TryLoop.Accurate n ∧ TryLoop.Accurate z ∧
      TryLoop.Accurate (op.value n z) ∧ t.get key = some (.integer (op.value n z)) := by
  rw [Trace,trace_iff,assign_eq] at run
  exact TryLoop.assigned run

def update : Option Slot → Code Store Unit
  | none => .done ()
  | some k => (assign k .inc 1).bind fun _ => .done ()

theorem update_eq (inc s) : store (update inc) s = TryLoop.update inc s := by
  cases inc with
  | none => rfl
  | some k =>
    rw [store,update,sequence,assign_eq,TryLoop.update]
    cases TryLoop.assign k .inc 1 s with
    | none => rfl
    | some pair => cases pair; rfl

end JsProof.Test262.TryLoopComposition
