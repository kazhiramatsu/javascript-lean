import FlowClassRegExpAdvance

/-! A global match appends to the result array using its array definition rule. The index write and length extension commit before advancing an empty match. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.MatchSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open ReplacementSchedule (proceed get get_iff write write_iff)
open ReplacementSchedule (advance advance_iff)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}
open RegExpExec (Request)
open OrdinaryAccess (Dispatcher Dispatches)
variable {set : Dispatcher S Q R}

def push (array n : Nat) (s : Text) : Plan (Heap S) Q R Unit := .read fun h =>
  match RegExpMatches.append h array n s with
  | none => .blocked "array result property"
  | some t => .write t (.done ())

theorem push_iff {array n s h t} :
    Runs sys (push array n s) h () t ↔ RegExpMatches.Appended h array n s t := by
  rw [push,Runs.read_iff,← RegExpMatches.append_iff]
  cases RegExpMatches.append h array n s with
  | none => exact ⟨fun no => (by cases no),fun no => by cases no⟩
  | some u =>
    rw [Runs.write_iff,Runs.done_iff,Option.some.injEq]
    exact ⟨fun ok => ok.2,fun eq => ⟨rfl,eq⟩⟩

def commit (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) (array n i : Nat) (s : Text) :=
  (push array n s).bind fun _ => advance m set ops q i s

theorem commit_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter)
    (q array n i s) :
    Implements sys (commit m set ops q array n i s) (RegExpMatches.commit ops q array n i s) := by
  intro h out t
  rw [commit,Runs.bind_iff,RegExpMatches.commit_iff]
  exact ⟨fun ⟨_,u,write,advanced⟩ =>
      ⟨u,push_iff.mp write,RegExpExec.advance_iff.mp ((advance_iff ok store ..).mp advanced)⟩,
    fun ⟨u,write,advanced⟩ => ⟨(),u,push_iff.mpr write,(advance_iff ok store ..).mpr
      (RegExpExec.advance_iff.mpr advanced)⟩⟩

def inspect (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) (array n : Nat) : Option ObjectId → Code S Q R (Option ObjectId)
  | none => .done (.normal none)
  | some i => next (get m ops i RegExpExec.zeroKey) fun v =>
      next (PatternActions.text m.conversion ops.strings v) (commit m set ops q array n i)

theorem inspect_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter)
    (q array n result) :
    Implements sys (inspect m set ops q array n result) (RegExpMatches.inspect ops q array n result) := by
  cases result with
  | none => exact Implements.done _
  | some i =>
    intro h out t
    rw [inspect,RegExpMatches.inspect]
    refine proceed (get_iff ok i RegExpExec.zeroKey) ?_
    intro v
    exact proceed (PatternActions.text_iff (ops := ops.strings) ok.conversion v)
      (commit_iff ok store q array n i)

def request (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) (array n : Nat) :=
  next (PatternProtocol.run m ops q.receiver q.subject) (inspect m set ops q array n)

theorem requested (ok : Models sys m ops) (store : Dispatches sys set ops.setter)
    {q array n h out t} :
    Runs sys (request m set ops q array n) h out t ↔ RegExpMatches.Next ops q array n h (out,t) := by
  rw [← RegExpMatches.next_iff,request,RegExpMatches.next]
  exact proceed (PatternProtocol.run_iff ok q.receiver q.subject)
    (inspect_iff ok store q array n)

end JsProof.Flow.MatchSchedule
