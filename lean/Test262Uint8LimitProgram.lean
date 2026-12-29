import Test262Uint8LimitMemory

/-!
Expand each dense for-of product in table order with its own mode and string binding. Reuse one destination for the whole script, retaining initial, reset and final bytes for any buffer identity and endian choice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Limit
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Objects.Buffers.Move JsProof.Objects.DataViews
open Uint8Decode (Request Called)

structure Table where
  inputs : List Text
  modes : List Text
  deriving Repr, DecidableEq, Lean.ToExpr

def Table.expand (t : Table) (clear : Bool) (expected : Option (Report × List Nat)) :=
  t.inputs.flatMap fun s => t.modes.map fun m => Command.mk s m clear expected

theorem Table.size (t : Table) (clear expected) :
    (t.expand clear expected).length = t.inputs.length * t.modes.length := by
  obtain ⟨inputs,modes⟩ := t
  unfold expand
  induction inputs with
  | nil => exact (Nat.zero_mul _).symm
  | cons s ss ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

inductive Program where
  | empty (t : Table) (counts : Report)
  | full (rejected normal : Table) (counts : Report) (values : List Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.size : Program → Nat
  | .empty .. => 0
  | .full .. => 3

def Program.commands : Program → List Command
  | .empty t report => t.expand false (some (report,[]))
  | .full bad good report image =>
    bad.expand false none ++ good.expand true (some (report,image))

def Program.start (p : Program) := List.replicate p.size 0

theorem command_count (bad good : Table) (report image) :
    (Program.full bad good report image).commands.length =
      bad.inputs.length * bad.modes.length + good.inputs.length * good.modes.length := by
  rw [Program.commands,List.length_append,Table.size,Table.size]

def test (xs : List Nat) : List Command → Bool
  | [] => true
  | cmd::cs => passed Uint8Decode.run [cmd.probe xs] && test (cmd.post xs) cs

theorem test_iff : test xs cmds = true ↔ ∃ ys, Chain xs cmds ys := by
  induction cmds generalizing xs with
  | nil => exact ⟨fun _ => ⟨_,.nil⟩,fun _ => rfl⟩
  | cons cmd cs ih =>
    rw [test,Bool.and_eq_true,checked_iff,ih]
    constructor
    · rintro ⟨ok,_,tail⟩
      exact ⟨_,.next ok tail⟩
    · rintro ⟨_,run⟩
      cases run with
      | next ok tail => exact ⟨ok,_,tail⟩

def approved (p : Program) := !p.commands.isEmpty && test p.start p.commands
def Runs (p : Program) := p.commands.isEmpty = false ∧ ∃ ys, Chain p.start p.commands ys

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.not_eq_true',test_iff,Runs]

theorem Runs.actual (ok : Runs p) (id : Nat) (le : Bool) (h : Bytes) :
    ∃ k t ys, paint id 0 p.start h = some k ∧ Execution id le k p.start p.commands t ys ∧
      Frame id p.size h t ∧ Points id le t 0 ys ∧ ys.length = p.size := by
  obtain ⟨_,ys,steps⟩ := ok
  have start : Octets p.start := zero_octets _
  obtain ⟨k,write⟩ := paint_total id 0 h start
  have fresh := painted (paint_sound write le) start
  obtain ⟨t,run,away,last,len⟩ := steps.execute fresh
  have size : p.start.length = p.size := List.length_replicate
  rw [size] at away len
  exact ⟨k,t,ys,write,run,fun i j disjoint =>
    (away i j disjoint).trans (frame write (Nat.le_of_eq size) i j disjoint),last,len.symm⟩

end JsProof.Test262.Uint8Limit
