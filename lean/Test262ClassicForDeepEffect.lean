import Test262ClassicForDeepRows
import Test262ClassicForLabelLocal

/-!
A nest executes each inner loop as the body of its parent.
The flat row table has its own generator. The scan correspondence
below keeps the full string and the final index at every level.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForDeep
open ClassicFor (Execution Final)
open ClassicForLabel (Counter Span Falling scan)
open ForOf (Exit Scalar)
open JsProof.Values (Text)

/-- The active coordinates form an immutable prefix for a child.
The only mutation of the enclosing loop index is its own increment. -/
abbrev Child := Row → Text → Exit × Text

structure Frame where
  index : Nat
  out : Text

def inside (f : Child) (path : Row) (s : Frame) : Exit × Frame :=
  let pair := f (path ++ [s.index]) s.out
  (pair.1,⟨s.index,pair.2⟩)

def counter (f : Child) (path : Row) (bound : Nat) : Counter Frame :=
  ⟨fun s => ⟨0,s.out⟩,fun s => bound - s.index,inside f path,
    fun s => ⟨s.index+1,s.out⟩,[]⟩

theorem falls (f path bound) : Falling (counter f path bound) := by
  intro s positive _
  change bound-(s.index+1)+1 = bound-s.index
  rw [Nat.sub_succ]
  exact Nat.sub_add_cancel positive

def appended (t : Text) : Exit × Text :=
  (.normal (some (.text t)),t)

def release (r : Final Frame) : Exit × Text := (r.exit.finish,r.state.out)

def evaluate : List Bound → Child
  | [],path,s => appended (s ++ line path)
  | b::bs,path,s =>
    let c := counter (evaluate bs) path (width b path)
    release (c.run ⟨0,s⟩).final

def Table (f : Child) (rs : Row → Rows) : Prop :=
  ∀ p t, f p t = appended (t ++ text (rs p))

def board (rs : Row → Rows) (p : Row) (i n : Nat) :=
  Band (fun j => rs (p ++ [j])) i n

def finalText (prior : Scalar) (n : Nat) (t : Text) : Final Frame :=
  ⟨.test,.normal (some (if n = 0 then prior else .text t)),⟨0,t⟩⟩

def answer (prior : Scalar) (i n : Nat) (t : Text) : Final Frame :=
  {finalText prior n t with state := ⟨i+n,t⟩}

theorem unroll {f rs} (ok : Table f rs) (p bound i n v s) :
    scan (counter f p bound) n v ⟨i,s⟩ =
      ⟨n+1,answer v i n (s ++ text (board rs p i n))⟩ := by
  induction n generalizing i v s with
  | zero =>
    change _ = (⟨1,answer v i 0 (s ++ [])⟩ : Span Frame)
    rw [List.append_nil]
    rfl
  | succ n ih =>
    let a := s ++ text (rs (p ++ [i]))
    have body : (counter f p bound).body ⟨i,s⟩ =
        (.normal (some (.text a)),⟨i,a⟩) := by
      change inside f p _ = _
      rw [inside,ok]
      rfl
    have step := ClassicForLabel.proceeds n v body rfl
    rw [step]
    change ClassicForLabel.extraTest (scan (counter f p bound) n (.text a) ⟨i+1,a⟩) = _
    rw [ih,board,board,Band,text_append,← List.append_assoc]
    cases n with
    | zero => rw [Band,text,List.append_nil]; rfl
    | succ n =>
      unfold ClassicForLabel.extraTest answer
      rw [Nat.succ_add i (n+1)]
      rfl

end JsProof.Test262.ClassicForDeep
