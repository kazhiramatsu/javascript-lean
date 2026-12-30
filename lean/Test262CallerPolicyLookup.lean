import Test262CallerPolicyStack
import Test262LegacyCallerState

/-!
Projection of the restricted accessor, with independent outcomes for the standard and observed getters. Each lookup records the accessor identity, receiver and argument list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallerPolicy
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects
open FunctionAccess (property poison readEvent receiver Log Layout Store)

/-- A pure access policy on caller in the fragment, relative to an unmodified
prototype and no own extension. The last policy is a logical control for the
non-disclosure condition alone, never treated as a successful implementation. -/
inductive Policy where
  | thrower
  | active
  | opaque
  deriving Repr, DecidableEq

def Policy.layout : Policy → Layout
  | .thrower => FunctionAccess.standard
  | _ => FunctionAccess.separate

inductive Answer where
  | hidden | disclosed | exception | opaque
  deriving Repr, DecidableEq

def Policy.query (policy : Policy) (kind : Kind) (s : Stack) : Answer :=
  match policy,kind with
  | .active,.sloppy => if visible s then .disclosed else .hidden
  | .opaque,.sloppy => .opaque
  | _,_ => .exception

def Answer.completion : Answer → Objects.Completion V
  | .hidden => .normal (.primitive .null)
  | .disclosed => .normal (.object 8)
  | .exception => .typeError
  | .opaque => .normal (.primitive (.flag true))

def Policy.answer (policy : Policy) (p : Form) := policy.query p.leaf p.frames

theorem parent_iff (policy : Policy) (k : Kind) (s : Stack) :
    policy.query k s = .disclosed ↔ policy = .active ∧ k = .sloppy ∧
      ∃ a tail, s = a :: tail ∧ a.strict = false := by
  rw [← visible_iff]
  cases policy <;> cases k <;> cases eq : visible s <;> simp only [Policy.query,eq] <;> decide

def Conceals (policy : Policy) :=
  ∀ k a tail, Frame.strict a = true → policy.query k (a::tail) ≠ .disclosed

theorem strict_hidden (policy : Policy) : Conceals policy := by
  intro k a tail strict seen
  obtain ⟨_,_,x,_,h,sloppy⟩ := (parent_iff ..).mp seen
  cases h
  cases strict.symm.trans sloppy

theorem active_parent (s : Stack) : Policy.active.query .sloppy (ordinary false :: s) =
    .disclosed ∧ LegacyCaller.Host.active.caller [.inner,.outer] .inner = .parent .outer :=
  ⟨rfl,rfl⟩

theorem getter_blocked (policy : Policy) (s : Stack) :
    policy.query .method s = .exception ∧ policy.query .strict s = .exception := by
  cases policy <;> exact ⟨rfl,rfl⟩

def child (p : Form) : Object :=
  match p.leaf with
  | .method => GeneratorMeta.fn 1 p.name 0
  | _ => FunctionAccess.active (.ordinary p.name)

theorem no_own (p : Form) :
    (child p).own (property .caller) = none ∧ (child p).prototype = some 1 := by
  unfold child
  cases p.leaf <;> exact ⟨rfl,rfl⟩

/-- Heap indices 0,1 are the object and function prototypes. 2..5 reserve
the accessor identities. 6 is the inspected child. 8 is the projected
parent, the global f in every disclosure. 9 and 10 are caller receivers. -/
def memory (policy : Policy) (p : Form) (log : Log) : Store :=
  ⟨[{},FunctionAccess.parent policy.layout,
    FunctionAccess.thrower,FunctionAccess.thrower,FunctionAccess.thrower,FunctionAccess.thrower,
    child p, FunctionAccess.prototype (.ordinary p.name),
    GeneratorMeta.fn 1 "f" 0,FunctionAccess.plain,FunctionAccess.plain],log⟩

def Policy.tick (pol : Policy) (log : Log) := log ++ [readEvent pol.layout .caller]

def getter (pol : Policy) (p : Form) : Calls Log := fun id r args h =>
  ((pol.answer p).completion,{h with extra := h.extra ++ [(id,r,args)]})

theorem lookup (pol : Policy) (p : Form) (log : Log) :
    Search (memory pol p log) 6 (property .caller) 2 (some ⟨1,poison pol.layout .caller⟩) :=
  .parent rfl (no_own p).1 (no_own p).2 (.own rfl (FunctionAccess.inherited _ _).1)

def Access (pol : Policy) (p : Form) (log : Log) (ans : Answer) (next : Log) : Prop :=
  Get (getter pol p) (memory pol p log) 6 (property .caller) receiver 2
    (ans.completion,memory pol p next)

theorem access_step (pol : Policy) (p : Form) (log : Log) :
    Access pol p log (pol.answer p) (pol.tick log) :=
  ⟨_,lookup pol p log,.getter⟩

theorem standard_step (p : Form) (log : Log) :
    Get FunctionAccess.invoke (memory .thrower p log) 6 (property .caller) receiver 2
      (.typeError,memory .thrower p (Policy.thrower.tick log)) :=
  ⟨_,lookup ..,.getter⟩

theorem unchanged (p : Form) (pol : Policy) (log : Log) :
    (memory pol p (pol.tick log)).nodes = (memory pol p log).nodes ∧
    (memory pol p (pol.tick log)).extra =
      log ++ [((pol.layout.getter .caller).id,.object 6,[])] :=
  ⟨rfl,rfl⟩

end JsProof.Test262.CallerPolicy
