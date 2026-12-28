import Test262LexicalForHistory
import Test262ClassicForCost

/-!
ForBodyEvaluation over one or two bindings. Both rows share the primary loop test. Capture in the condition precedes its comparison. Capture during ++i occurs after the environment copy and before the write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalFor
open JumpLet (Frame)
open ForOf (Scalar)
open ClassicFor (Loop)

structure Local where
  current : Frame
  seed : Ref
  saved : List Ref := []

def initial (offset : Nat) : Local :=
  ⟨origin offset,capture (origin offset),[]⟩

def copy (s : Local) := {s with current := s.current.copy}

def push (s : Local) (f : Ref) := {s with saved := s.saved ++ [f]}

def condition (p : Phase) (s : Local) :=
  if p = .guard then push s (capture s.current) else s

def statement (p : Phase) (s : Local) :=
  match p with
  | .initializer => push s s.seed
  | .body => push s (capture s.current)
  | _ => s

def increment (p : Phase) (s : Local) :=
  let t := if p = .update then push s (capture s.current) else s
  {t with current := s.current.bump 0}

def move (p : Phase) (s : Local) := increment p (copy (statement p (condition p s)))

def result (p : Phase) (n : Nat) (s : Local) : Local :=
  ⟨terminal n s.current,s.seed,s.saved ++ snapshots p s.seed n s.current⟩

theorem current_move (p s) : (move p s).current = advance s.current := by
  cases p <;> rfl

theorem saved_move (p s) :
    (move p s).saved = s.saved ++ [select s.seed s.current p] := by
  cases p <;> rfl

theorem seed_move (p s) : (move p s).seed = s.seed := by cases p <;> rfl

theorem done (p s) : result p 0 s = condition p s := by
  rw [result,terminal,snapshots,condition]
  by_cases h : p = .guard
  · rw [ite_eq_left h,ite_eq_left h];rfl
  · rw [ite_eq_right h,ite_eq_right h,List.append_nil]

theorem first (p n s) : result p n (move p s) = result p (n+1) s := by
  rw [result,current_move,seed_move,saved_move,result,snapshots,terminal,
    List.append_assoc,List.singleton_append]

structure State where
  a : Local
  b : Option Local

def State.transform (s : State) (f : Local → Local) : State := ⟨f s.a,s.b.map f⟩

def start (offset : Option Nat) : State := ⟨initial 0,offset.map initial⟩

def advanceState (p : Phase) (s : State) := s.transform (move p)
def finalState (p : Phase) (n : Nat) (s : State) := s.transform (result p n)

theorem final_zero (p s) : finalState p 0 s = s.transform (condition p) := by
  obtain ⟨a,b⟩ := s
  cases b <;> simp only [finalState,State.transform,Option.map,done]

theorem final_succ (p n s) :
    finalState p n (advanceState p s) = finalState p (n+1) s := by
  obtain ⟨a,b⟩ := s
  cases b <;> simp only [finalState,advanceState,State.transform,Option.map,first]

def flag (x : Bool) : Objects.Value := .primitive (.flag x)

def pushed (p : Phase) (s : State) : Option Scalar :=
  match p with
  | .initializer | .body => some (.num ((s.b.getD s.a).saved.length+1))
  | _ => none

/-- A second declaration, when present, is copied and incremented with the
first. Each column stores its own function identities and addresses. -/
def loop (p : Phase) (limit : Nat) : Loop State :=
  ⟨ClassicFor.skip,
    fun s => (.ok (),s.transform copy),
    fun s => (.ok (flag (decide (s.a.current.index < limit))),s.transform (condition p)),
    fun s => (.normal (pushed p s),s.transform (statement p)),
    fun s => (.ok (),s.transform (increment p))⟩

end JsProof.Test262.LexicalFor
