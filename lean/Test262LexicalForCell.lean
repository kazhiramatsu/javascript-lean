import Test262JumpLetCell

/-!
The iteration head is copied before the increment expression. Capturing that new environment before ++i sees the write to that same cell. A reference captured before the copy instead retains the older value across any number of later iterations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalFor
open JumpLet (Frame copied written)
open ForOf.Lexical (Atom Answer Address Closure num preserved)
open ClassicForCells (Advance live)

inductive Phase where
  | initializer | guard | body | update
  deriving Lean.ToExpr, DecidableEq

def origin (offset : Nat) : Frame := ⟨⟨.tdz,[]⟩,offset,0⟩
def advance (s : Frame) := s.copy.bump 0

theorem next (s : Frame) :
    Advance s.cell (advance s).cell ∧
    s.cell.address ≠ (advance s).cell.address ∧
    (advance s).index = s.index+1 ∧
    (advance s).history.locals.length = s.history.locals.length+1 := by
  have archived : Advance s.cell s.copy.cell := by
    rw [(copied s).1];exact .copy .refl
  exact ⟨.write archived (written s.copy 0).1,
    fun eq => (copied s).2.1 (eq.trans (written s.copy 0).2.1),rfl,(copied s).2.2.2.2⟩

def terminal : Nat → Frame → Frame
  | 0,s => s
  | n+1,s => terminal n (advance s)

theorem advance_steps {start : ClassicForCells.Cell} (n : Nat) (s : Frame)
    (pre : Advance start s.cell) : Advance start (terminal n s).cell := by
  induction n generalizing s with
  | zero => exact pre
  | succ n ih =>
    have archived : Advance start s.copy.cell := by
      rw [(copied s).1];exact .copy pre
    exact ih (advance s) (.write archived (written s.copy 0).1)

theorem position (n : Nat) (s : Frame) :
    (terminal n s).index = s.index+n ∧
    (terminal n s).history.locals.length = s.history.locals.length+n := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨x,h⟩ := ih (advance s)
    rw [terminal,x,h,(next s).2.2.1,(next s).2.2.2]
    simp only [Nat.add_assoc,Nat.add_comm 1 n,and_self]

theorem retained {f : Closure} {v : Atom} (n : Nat) (s : Frame)
    (held : f.invoke s.history = some (.normal v)) :
    f.invoke (terminal n s).cell.memory = some (.normal v) :=
  preserved ((advance_steps n s .refl).preserves held) _ _

theorem current (n : Nat) (s : Frame) :
    s.cell.capture.invoke (terminal n s).cell.memory = some (.normal (num s.index)) := by
  cases n with
  | zero => exact live _
  | succ n => exact retained n (advance s) (live _)

theorem carried {t : Frame} {x : Nat} {f : Closure}
    (held : f = t.cell.capture) (value : t.index = x) (n : Nat) :
    f.invoke (terminal n t).cell.memory = some (.normal (num x)) := by
  rw [held,current,value]

theorem write_capture {s t : ClassicForCells.Cell} {v : Atom}
    (h : s.write v = some t) : s.capture = t.capture := by
  obtain ⟨history,parent,isConst,old⟩ := s
  cases isConst with
  | false => cases h;rfl
  | true => cases h

theorem update_sees_write (n : Nat) (s : Frame) :
    s.copy.cell.capture.invoke (terminal n (advance s)).cell.memory =
      some (.normal (num (s.index+1))) := by
  exact carried (t := advance s) (write_capture (written s.copy 0).1) (next s).2.2.1 n

structure Ref where
  id : Nat
  fn : Closure

def capture (s : Frame) : Ref := ⟨s.history.locals.length,s.cell.capture⟩

theorem captured_address (s : Frame) :
    AsyncNamedScope.get (none::(capture s).fn.env) = some (.iteration (capture s).id) := rfl

abbrev Observation := Nat × Option Answer

def invoke (out : Frame) (ref : Ref) : Observation :=
  (ref.id,ref.fn.invoke out.cell.memory)

def expected (site value : Nat) : Observation := (site,some (.normal (num value)))

end JsProof.Test262.LexicalFor
