import Test262LexicalForCell

/-!
Arbitrary bounds, arbitrary starting offset and four capture positions. Each row reports the fresh closure id as well as the value obtained from its retained address at the end. A capture in the condition contributes an extra final row.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalFor
open JumpLet (Frame copied)
open ForOf.Lexical (num preserved)
open ClassicForCells (live)

/-- The initializer reuses its one closure. Body and guard captures refer
to the live pre-copy cell, update captures to its newly allocated copy. -/
def select (seed : Ref) (s : Frame) : Phase → Ref
  | .initializer => seed
  | .body | .guard => capture s
  | .update => capture s.copy

def snapshots (phase : Phase) (seed : Ref) : Nat → Frame → List Ref
  | 0,s => if phase = .guard then [capture s] else []
  | n+1,s => select seed s phase :: snapshots phase seed n (advance s)

def size (p : Phase) (n : Nat) := if p = .guard then n+1 else n

theorem count (p seed n s) : (snapshots p seed n s).length = size p n := by
  induction n generalizing s with
  | zero => cases p <;> rfl
  | succ n ih =>
    rw [snapshots,List.length_cons,ih]
    cases p <;> rfl

def valueAt (p : Phase) (offset k : Nat) :=
  match p with
  | .initializer => offset
  | .guard | .body => offset+k
  | .update => offset+k+1

def siteAt (p : Phase) (k : Nat) :=
  match p with
  | .initializer => 0
  | .guard | .body => k+1
  | .update => k+2

def response (p : Phase) (offset k : Nat) := expected (siteAt p k) (valueAt p offset k)

def forecast (p : Phase) (offset : Nat) : Nat → Nat → List Observation
  | 0,k => if p = .guard then [response p offset k] else []
  | n+1,k => response p offset k :: forecast p offset n (k+1)

theorem invocation {out : Frame} {ref : Ref} {index value : Nat}
    (id : ref.id = index) (ret : ref.fn.invoke out.cell.memory = some (.normal (num value))) :
    invoke out ref = expected index value := by
  rw [invoke,expected,id,ret]

structure Aligned (seed : Ref) (s : Frame) (offset k : Nat) : Prop where
  seedId : seed.id = 0
  seedValue : seed.fn.invoke s.history = some (.normal (num offset))
  currentId : s.history.locals.length = k+1
  index : s.index = offset+k

theorem starts (offset : Nat) :
    Aligned (capture (origin offset)) (origin offset).copy offset 0 :=
  ⟨rfl,live _,rfl,rfl⟩

variable {seed : Ref} {s : Frame} {offset k : Nat}

theorem Aligned.step (a : Aligned seed s offset k) :
    Aligned seed (advance s) offset (k+1) := by
  refine ⟨a.seedId,preserved a.seedValue _ _,?_,?_⟩
  · rw [(next s).2.2.2,a.currentId]
  · rw [(next s).2.2.1,a.index,Nat.add_assoc]

theorem seen_before (a : Aligned seed s offset k) (n : Nat) :
    invoke (terminal n s) (capture s) = expected (k+1) (offset+k) :=
  invocation a.currentId (carried (t := s) rfl a.index n)

theorem seen_after (a : Aligned seed s offset k) (n : Nat) :
    invoke (terminal n (advance s)) (capture s.copy) = expected (k+2) (offset+k+1) := by
  have same := write_capture (JumpLet.written s.copy 0).1
  have index : (advance s).index = offset+k+1 := by rw [(next s).2.2.1,a.index]
  exact invocation a.step.currentId (carried (t := advance s) same index n)

theorem observations (a : Aligned seed s offset k) (p : Phase) (n : Nat) :
    (snapshots p seed n s).map (invoke (terminal n s)) = forecast p offset n k := by
  induction n generalizing s k with
  | zero =>
    cases p with
    | guard => exact congrArg (fun v => [v]) (seen_before a 0)
    | _ => rfl
  | succ n ih =>
    rw [snapshots,List.map_cons,forecast,terminal,ih a.step]
    refine congrArg (fun v => v :: forecast p offset n (k+1)) ?_
    cases p with
    | initializer => exact invocation a.seedId (retained n (advance s) a.step.seedValue)
    | guard | body => exact seen_before a (n+1)
    | update => exact seen_after a n

end JsProof.Test262.LexicalFor
