import Test262ClassicForCellsCell

/-!
One projected, mutable lexical variable with a fresh head copy and a new copy after every continuing body. The shadowing block allocates an ephemeral inner site, leaves immediately and cannot capture or leak its site. Old loop bindings remain distinct even across later writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpLet
open ClassicForCells (Cell fresh live retired)
open ForOf.Lexical (Memory num load preserved)
open GeneratorMeta (V)
open Values (Text)

structure Frame where
  history : Memory
  index : Nat
  total : Nat

def Frame.cell (s : Frame) : Cell := ⟨s.history,[],false,num s.index⟩
def Frame.bump (s : Frame) (width : Nat) :=
  {s with index := s.index+1,total := s.total+width}
def Frame.copy (s : Frame) := {s with history := s.cell.memory}
def Frame.next (s : Frame) (width : Nat) := (s.bump width).copy
def initial (total : Nat) : Frame := Frame.copy ⟨⟨.tdz,[]⟩,0,total⟩

theorem starts (total : Nat) :
    (initial total).cell.value = num 0 ∧ (initial total).history.locals.length = 1 ∧
    (initial total).cell.leave = some .referenceError := ⟨rfl,rfl,rfl⟩

theorem written (s : Frame) (w : Nat) :
    s.cell.write (num (s.index+1)) = some (s.bump w).cell ∧
    (s.bump w).cell.address = s.cell.address ∧
    s.cell.capture.invoke (s.bump w).cell.memory = some (.normal (num (s.index+1))) :=
  by
    have wrote : s.cell.write (num (s.index+1)) = some (s.bump w).cell := rfl
    have h := ClassicForCells.live_write wrote
    exact ⟨wrote,h.2.symm,h.1⟩

theorem copied (s : Frame) :
    s.copy.cell = s.cell.copy ∧ s.cell.address ≠ s.copy.cell.address ∧
    s.copy.cell.value = s.cell.value ∧ s.copy.cell.parent = s.cell.parent ∧
    s.copy.history.locals.length = s.history.locals.length+1 := by
  refine ⟨rfl,(fresh (c := s.cell) rfl).1,rfl,rfl,?_⟩
  simp only [Frame.copy,Frame.cell,Cell.memory,Memory.bind,List.length_append,
    List.length_cons,List.length_nil]

def shadow (s : Frame) (text : Text) : Cell :=
  ⟨s.cell.memory,s.cell.env,false,.primitive (.text text)⟩

theorem hide (s : Frame) (text : Text) :
    (shadow s text).address ≠ s.cell.address ∧
    (shadow s text).capture.invoke (shadow s text).memory = some (.normal (.primitive (.text text))) ∧
    (shadow s text).leave = some (.normal (num s.index)) ∧
    s.cell.capture.invoke (shadow s text).memory = some (.normal (num s.index)) := by
  have old := preserved (live s.cell) false (.primitive (.text text))
  exact ⟨Ne.symm (copied s).2.1,live _,old,old⟩

def advance (w : Nat) : Nat → Frame → Frame
  | 0,s => s
  | n+1,s => advance w n (s.next w)

theorem archive (w n : Nat) (s : Frame) :
    ClassicForCells.Advance s.cell (advance w n s).cell := by
  induction n generalizing s with
  | zero => exact .refl
  | succ n ih =>
    suffices extend : ∀ {a b c}, ClassicForCells.Advance a b →
        ClassicForCells.Advance b c → ClassicForCells.Advance a c from
      extend (.copy (.write .refl (written s w).1)) (ih (s.next w))
    intro a b c pre post
    induction post with
    | refl => exact pre
    | copy _ rest => exact .copy rest
    | write _ hit rest => exact .write rest hit

theorem retained_writes {a b c : Cell} {v : ForOf.Lexical.Atom}
    (write : a.write v = some b)
    (steps : ClassicForCells.Advance b.copy c) :
    a.capture.invoke c.memory = some (.normal v) := by
  obtain ⟨h,p,f,x⟩ := a
  cases f with
  | true => cases write
  | false =>
    cases write
    exact retired (c := ⟨h,p,false,v⟩) rfl steps

theorem retained (w n : Nat) (s : Frame) :
    s.cell.capture.invoke (advance w (n+1) s).cell.memory =
      some (.normal (num (s.index+1))) := by
  rw [advance]
  have steps := archive w n (s.next w)
  change ClassicForCells.Advance (s.bump w).copy.cell _ at steps
  rw [(copied (s.bump w)).1] at steps
  exact retained_writes (written s w).1 steps

theorem counts (w n : Nat) (s : Frame) :
    (advance w n s).index = s.index+n ∧
    (advance w n s).total = s.total+n*w ∧
    (advance w n s).history.locals.length = s.history.locals.length+n := by
  induction n generalizing s with
  | zero => exact ⟨rfl,by rw [Nat.zero_mul];rfl,rfl⟩
  | succ n ih =>
    obtain ⟨i,c,h⟩ := ih (s.next w)
    rw [advance]
    refine ⟨?_,?_,?_⟩
    · rw [i]
      change s.index+1+n = _
      rw [Nat.add_assoc,Nat.add_comm 1 n]
    · rw [c,Nat.succ_mul]
      change s.total+w+n*w = _
      rw [Nat.add_assoc,Nat.add_comm w]
    · rw [h,Frame.next,(copied _).2.2.2.2]
      change s.history.locals.length+1+n = _
      rw [Nat.add_assoc,Nat.add_comm 1 n]

end JsProof.Test262.JumpLet
