import Test262AtomicWaitGateArguments

/-!
Executable early exits for DoWait and Atomics.notify. The independent replay passes every coercion and callback to an arbitrary state observer. Accepted cases must finish without invoking any pending-operation continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitGate
open Objects.TypedArrays (Element Fixed Witness)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)

inductive Tail where
  | notify (count : Arg)
  | wait (asyncMode : Bool) (expected timeout : Arg)
  deriving Lean.ToExpr, Repr

def Tail.op : Tail → AtomicAccess.Op
  | .notify _ => .notify
  | .wait true _ _ => .waitAsync
  | .wait false _ _ => .wait

def Layout.valueSlot (l : Layout) : Slot := if l.big then .int64 else .int32

def Tail.valid (l : Layout) (defs : Declarations) : Tail → Bool
  | .notify x => x.fits defs .count
  | .wait _ x y => x.fits defs l.valueSlot && y.fits defs .timeout

structure Call where
  index : Arg
  tail : Tail
  deriving Lean.ToExpr, Repr

def Call.valid (l : Layout) (defs : Declarations) (c : Call) :=
  c.index.fits defs .index && c.tail.valid l defs

/-- This boundary precedes AgentCanSuspend for wait and GetWaiterList
for notify. The location contains the validated index and receiver. -/
inductive Pending where
  | notify (loc : Location) (count : Nat)
  | wait (loc : Location) (asyncMode : Bool) (expected timeout : Nat)

inductive Answer where
  | raised (fault : Fault)
  | zero
  deriving Lean.ToExpr, DecidableEq, Repr

def Answer.value : Answer → Except Fault Nat
  | .raised f => .error f
  | .zero => .ok 0

inductive Next where
  | done (answer : Answer)
  | pending (p : Pending)

structure Route where
  next : Next
  log : List Event

def Route.prepend (es : List Event) (r : Route) : Route := ⟨r.next,es ++ r.log⟩

def taking (defs : Declarations) (slot : Slot) (x : Arg) (k : Nat → Route) : Route :=
  match x.coerce slot with
  | .error f => ⟨.done (.raised f),x.events defs slot⟩
  | .ok n => (k n).prepend (x.events defs slot)

def Tail.route (l : Layout) (defs : Declarations) (loc : Location) : Tail → Route
  | .notify count =>
    taking defs .count count fun n =>
      if l.shared then ⟨.pending (.notify loc n),[]⟩ else ⟨.done .zero,[]⟩
  | .wait asyncMode expected timeout =>
    taking defs l.valueSlot expected fun value =>
      taking defs .timeout timeout fun t =>
        ⟨.pending (.wait loc asyncMode value t),[]⟩

def Call.route (l : Layout) (defs : Declarations) (c : Call) : Route :=
  match AtomicAccess.validate c.tail.op l.target with
  | none => ⟨.done (.raised .typeError),[]⟩
  | some checked =>
    taking defs .index c.index fun i =>
      if i < checked.count then c.tail.route l defs (checked.loc i)
      else ⟨.done (.raised .rangeError),[]⟩

abbrev Record (S : Type) := S → Event → S
abbrev Resume (S : Type) := Pending → Request S

def Route.replay (r : Route) (mark : Record S) (resume : Resume S) (s : S) :=
  let t := r.log.foldl mark s
  match r.next with
  | .done ans => (ans.value,t)
  | .pending p => resume p t

def Arg.convert (defs : Declarations) (slot : Slot) (x : Arg) (mark : Record S) (s : S) :=
  (x.coerce slot,(x.events defs slot).foldl mark s)

def attempt (defs : Declarations) (slot : Slot) (x : Arg) (mark : Record S)
    (k : Nat → Request S) (s : S) : Except Fault Nat × S :=
  match x.convert defs slot mark s with
  | (.error f,t) => (.error f,t)
  | (.ok n,t) => k n t

def Tail.eval (l : Layout) (defs : Declarations) (mark : Record S)
    (resume : Resume S) (loc : Location) : Tail → Request S
  | .notify count =>
    attempt defs .count count mark fun n t =>
      if l.shared then resume (.notify loc n) t else (.ok 0,t)
  | .wait asyncMode expected timeout =>
    attempt defs l.valueSlot expected mark fun value =>
      attempt defs .timeout timeout mark fun t =>
        resume (.wait loc asyncMode value t)

def Call.eval (l : Layout) (defs : Declarations) (c : Call) (mark : Record S)
    (resume : Resume S) : Request S :=
  AtomicAccess.invoke c.tail.op l.target (c.index.convert defs .index mark)
    (fun loc => c.tail.eval l defs mark resume loc)

theorem folded (mark : Record S) (s : S) (xs ys : List Event) :
    (xs ++ ys).foldl mark s = ys.foldl mark (xs.foldl mark s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => exact ih (mark s e)

theorem prepended (es : List Event) (r : Route) (mark : Record S) (resume : Resume S) (s : S) :
    (r.prepend es).replay mark resume s = r.replay mark resume (es.foldl mark s) := by
  cases r with
  | mk next log =>
    cases next <;> unfold Route.prepend Route.replay <;> rw [folded]

theorem taken (defs : Declarations) (slot : Slot) (x : Arg) (mark : Record S) (resume : Resume S)
    (k : Nat → Route) (s : S) :
    (taking defs slot x k).replay mark resume s =
      attempt defs slot x mark (fun n => (k n).replay mark resume) s := by
  unfold taking attempt Arg.convert
  cases x.coerce slot
  · rfl
  · exact prepended _ _ _ _ _

theorem Tail.sound (l : Layout) (defs : Declarations) (loc : Location) (tail : Tail)
    (mark : Record S) (resume : Resume S) (s : S) :
    (tail.route l defs loc).replay mark resume s = tail.eval l defs mark resume loc s := by
  cases tail with
  | notify count =>
    rw [Tail.route,taken,Tail.eval]
    cases shared : l.shared <;> rfl
  | wait mode x y =>
    rw [Tail.route,taken,Tail.eval]
    unfold attempt Arg.convert
    cases x.coerce l.valueSlot with
    | error => rfl
    | ok n =>
      dsimp only
      exact taken defs .timeout y mark resume (fun t => ⟨.pending (.wait loc mode n t),[]⟩) _

theorem Call.sound (l : Layout) (defs : Declarations) (c : Call)
    (mark : Record S) (resume : Resume S) (s : S) :
    (c.route l defs).replay mark resume s = c.eval l defs mark resume s := by
  unfold Call.eval AtomicAccess.invoke AtomicAccess.access Call.route
  cases v : AtomicAccess.validate c.tail.op l.target with
  | none => rfl
  | some checked =>
    dsimp only
    rw [taken]
    unfold attempt Arg.convert
    cases c.index.coerce .index with
    | error => rfl
    | ok n =>
      by_cases less : n < checked.count
      · simp only [ite_eq_left less]
        exact Tail.sound _ _ _ _ _ _ _
      · simp only [ite_eq_right less]
        rfl

end JsProof.Test262.AtomicWaitGate
