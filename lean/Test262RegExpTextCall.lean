import Test262RegExpTextFunction

/-! Literal argument evaluation follows a successful identifier lookup.
The regular expression is allocated once per invocation. A second argument
may be evaluated after this step and before the borrowed method lookup.
Every assertion passes its final heap on to the next one. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBorrowedText
open Objects
open StringScripts (World State)
open RegExpMatch (Lookup)
open RegExpIterator (globalId)
open RegExpProtocol (initial)
open PrimitiveHome (key)

def binding (f : Header) : Lookup :=
  ⟨globalId,key f.name,.object initial.nodes.length⟩

structure Call where
  context : RegExpCursor.Context
  literal : Literal
  full : Bool

def Call.self (x : Call) := Objects.Value.object x.context.id
def Call.inst (x : Call) : RegExpProtocol.Instance := ⟨x.context,x.literal.flags⟩
def Call.ops (x : Call) : Objects.RegExpMatches.Ops State :=
  if x.full then RegExpUnicodeMatch.ops (some x.inst) []
  else RegExpMatches.ops (some x.inst) []

def prepare (f : Header) (h : World) (r : Literal) : Option (Call × World) := do
  if (binding f).check h &&
      decide (h.node initial.nodes.length = some (f.functionNode (initial.nodes.length+1))) then
    let p ← compile r
    let (c,t) := RegExpCursor.create ⟨p.code,r.flags⟩ h
    return (⟨c,r,p.full⟩,t)
  else none

structure Prepared (f : Header) (h : World) (r : Literal) (x : Call) (t : World) : Prop where
  resolved : (binding f).Read h
  function : h.node initial.nodes.length = some (f.functionNode (initial.nodes.length+1))
  source : x.literal = r
  code : compile r = some ⟨x.context.code,x.full⟩
  created : RegExpCursor.create ⟨x.context.code,r.flags⟩ h = (x.context,t)
  fresh : h.node x.context.id = none
  literal : t.node x.context.id = some StringFlags.literal
  slots : x.context.slots x.context.id = some x.context.code
  parameter : Local f.formal x.self

theorem prepared (ok : prepare f h r = some (x,t)) : Prepared f h r x t := by
  unfold prepare at ok
  split at ok
  next both =>
    obtain ⟨get,ready⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨p,read,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    obtain ⟨miss,here,_⟩ := RegExpCursor.allocated ⟨p.code,r.flags⟩ h
    exact ⟨Lookup.read get,of_decide_eq_true ready,rfl,read,rfl,miss,here,
      RegExpCursor.Context.branded _,local_binding _ _⟩
  next => cases ok

structure Script (α : Type) where
  header : Header
  rows : List α
  deriving Lean.ToExpr

abbrev Action (α : Type) := Header → World → α → Option World
abbrev Semantics (α : Type) := Header → World → α → World → Prop

variable {α : Type} {run : Action α} {sem : Semantics α}
def Sound (run : Action α) (sem : Semantics α) :=
  ∀ {f h r t}, run f h r = some t → sem f h r t

def execute (run : Action α) (f : Header) : World → List α → Option World
  | h,[] => some h
  | h,r :: rest => do
    let t ← run f h r
    execute run f t rest

inductive Executed (sem : Semantics α) (f : Header) : World → List α → World → Prop where
  | nil : Executed sem f h [] h
  | cons : sem f h r t → Executed sem f t rest u → Executed sem f h (r :: rest) u

theorem executed (sound : Sound run sem) (ok : execute run f h rows = some u) :
    Executed sem f h rows u := by
  induction rows generalizing h with
  | nil => cases ok;exact .nil
  | cons r rest ih =>
    rw [execute] at ok
    obtain ⟨t,first,next⟩ := Assign.bind_some_iff.mp ok
    exact .cons (sound first) (ih next)

def check (run : Action α) (p : Script α) :=
  match install initial p.header with
  | none => false
  | some h => (execute run p.header h p.rows).isSome

def Verified (sem : Semantics α) (p : Script α) :=
  ∃ h t, Installed initial p.header h ∧ Executed sem p.header h p.rows t

theorem verified (sound : Sound run sem) (ok : check run p = true) :
    Verified sem p := by
  unfold check at ok
  split at ok
  next => cases ok
  next h ready =>
    cases hit : execute run p.header h p.rows with
    | none => rw [hit] at ok;cases ok
    | some t => exact ⟨h,t,installed ready,executed sound hit⟩

end JsProof.Test262.RegExpBorrowedText
