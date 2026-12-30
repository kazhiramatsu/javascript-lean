import Test262ClassCaptureArgsObject
import ObjectGeneratorValidate
import Test262AsyncPromise

/-!
Each activation has its own local arguments object. Function identity tags separate the disjoint projections. Parameter evaluation runs before generator suspension. The async example has no await and no subscribers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassCaptureArgs
open JsProof.Objects
open JsProof.Values (Text)
open GeneratorMeta (V key num flag ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)


inductive Role where
  | regular | getter | setter | generator | asynchronous
  deriving Repr, DecidableEq, Lean.ToExpr

def arity : Role → Nat
  | .getter => 0
  | _ => 1

structure Identity where
  frame : Role
  address : ObjectId
  deriving Repr, DecidableEq

def identity (r : Role) : Identity := ⟨r,ArgumentProbes.arg⟩

theorem fresh {a b} (ne : a ≠ b) : identity a ≠ identity b :=
  fun same => ne (congrArg Identity.frame same)

inductive Position where
  | formal | body
  deriving Repr, DecidableEq

abbrev History := List (Position × Identity)

def prepare (r : Role) : History :=
  if r = .getter then [] else [(.formal,identity r)]

def store (r : Role) (old : History) : History := old ++ [(.body,identity r)]
def writes (r : Role) := store r (prepare r)

theorem same_actuals (r : Role) (hasDefault : r ≠ .getter) :
    writes r = [(.formal,identity r),(.body,identity r)] := by
  rw [writes,prepare,ite_eq_right hasDefault];rfl

structure Iterator where
  phase : Generator.Phase
  changes : History

def suspended : Iterator := ⟨.suspendedStart,prepare .generator⟩
def running (s : Iterator) : Iterator := {s with phase := .executing}
def finished : Iterator := ⟨.completed,writes .generator⟩

def generator : Generator.Steps Unit Unit Iterator Unit where
  slot s id := if id = 0 then .present () s.phase () else .noState
  start s _ := some (.normal (),⟨.completed,store .generator (running s).changes⟩)
  done s _ := some (.normal (),s)

theorem resume :
    suspended.changes = [(.formal,identity .generator)] ∧
    Generator.Resumed generator suspended () (.object 0) (.normal (),finished) ∧
    Generator.Resumed generator (running suspended) () (.object 0) (.typeError,running suspended) ∧
    Generator.Resumed generator finished () (.object 0) (.normal (),finished) :=
  ⟨rfl,Generator.resume_iff.mp rfl,Generator.resume_iff.mp rfl,Generator.resume_iff.mp rfl⟩

abbrev Queue := Async.State Unit
def okResult := Async.Outcome.fulfilled (.scalar .undef)

def asyncBegin (q : Queue) := (q.alloc,prepare .asynchronous)
def asyncEnd (q : Queue) := q.alloc.notify q.fresh [] okResult

def asyncFinish (q : Queue) : Option (History × Queue) := do
  let (pending,pattern) := asyncBegin q
  let events := store .asynchronous pattern
  let next ← pending.settle q.fresh okResult
  pure (events,next)

theorem synchronous (q : Queue) :
    (asyncBegin q).1.lookup q.fresh = some (.pending []) ∧
    asyncFinish q = some (writes .asynchronous,asyncEnd q) ∧
    (asyncEnd q).lookup q.fresh = some (.settled okResult) ∧
    (asyncEnd q).queue = q.queue ∧ (asyncEnd q).unhandled = q.unhandled := by
  refine ⟨q.allocated,?_,q.alloc.put_here _ _,?_,rfl⟩
  · change (q.alloc.settle q.fresh okResult >>= fun t => some (writes .asynchronous,t)) = _
    rw [Async.State.settle_pending q.allocated okResult rfl];rfl
  · exact List.append_nil _

def Delivered (r : Role) (h : History) : Prop :=
  match r with
  | .generator =>
    Generator.Resumed generator suspended () (.object 0) (.normal (),⟨.completed,h⟩)
  | .asynchronous => ∀ q : Queue, asyncFinish q = some (h,asyncEnd q)
  | other => h = store other (prepare other)

theorem delivered (r : Role) : Delivered r (writes r) := by
  cases r with
  | generator => exact resume.2.1
  | asynchronous => exact fun q => (synchronous q).2.1
  | _ => rfl

def matched (k : Role) (s : Option Text) : Prop :=
  (args s).length = arity k ∧
    (∀ t, s = some t → Defaulted t) ∧
    OwnRead (args s) Assign.lengthKey (num (args s).length) ∧
    ArgumentProbes.read (ArgumentProbes.activation true (args s)) ArgumentProbes.arg
      ArgumentScripts.calleeKey =
      some (.typeError,ArgumentProbes.activation true (args s)) ∧
    Delivered k (writes k)

theorem captured {r : Role} {s : Option Text} (arityOK : (args s).length = arity r) :
    matched r s :=
  ⟨arityOK,fun _ _ => defaulted _,actual_length _,ArgumentProbes.callee_strict _,delivered _⟩

end JsProof.Test262.ClassCaptureArgs
