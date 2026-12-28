import Test262RegExpProtocolCheck

/-! A checked interpreter is supplied for the selected symbol. Each
statement starts with the heap produced by the preceding assertion.
Local conversion methods and their object identity live across calls. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpProtocol
open Objects
open StringScripts (State World)
open StringCast (Fields Registry Frame load Initialized initialized)
abbrev Runner := Option Instance → Registry → World → Objects.Value → Objects.Value →
  Option (Outcome State Objects.Value)
abbrev Semantics := Option Instance → Registry → World → Objects.Value → Objects.Value →
  Outcome State Objects.Value → Prop

structure Row where
  target : Target
  arg : Operand
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  localFields : Option Fields
  rows : List Row
  deriving Lean.ToExpr

def begin : Option Fields → Option (Slot × Frame)
  | none => some (none,⟨initial,[]⟩)
  | some fields => do
    let (v,x) ← load ⟨initial,[]⟩ (.object fields)
    return (some v,x)

inductive Began : Option Fields → Slot → Frame → Prop where
  | empty : Began none none ⟨initial,[]⟩
  | localObject : Initialized ⟨initial,[]⟩ (.object fields) v x → Began (some fields) (some v) x

theorem began (ok : begin f = some (slot,x)) : Began f slot x := by
  cases f with
  | none => cases ok;exact .empty
  | some fields =>
    rw [begin] at ok
    obtain ⟨⟨v,y⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .localObject (initialized made)

variable {k : Kind} {run : Runner} {semantics : Semantics}

def Sound (run : Runner) (semantics : Semantics) :=
  ∀ {src ms h receiver arg out}, run src ms h receiver arg = some out →
    semantics src ms h receiver arg out

def step (k : Kind) (run : Runner) (slot : Slot) (ms : Registry) (h : World) (r : Row) :
    Option World := do
  let (src,v,t) ← prepare k slot h r.target
  let arg ← Operand.eval t slot r.arg
  let out ← run src ms t v arg
  inspect r.expected out

def Step (k : Kind) (semantics : Semantics) (slot : Slot) (ms : Registry) (h : World)
    (r : Row) (u : World) :=
  ∃ src v t arg out, Prepared k slot h r.target src v t ∧ Evaluated t slot r.arg arg ∧
    semantics src ms t v arg out ∧ Observed r.expected out u

theorem stepped (sound : Sound run semantics) (ok : step k run slot ms h r = some u) :
    Step k semantics slot ms h r u := by
  obtain ⟨⟨src,v,t⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨arg,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,called,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨src,v,t,arg,out,prepared ready,evaluated got,sound called,observed done⟩

def execute (k : Kind) (run : Runner) (slot : Slot) (ms : Registry) :
    World → List Row → Option World
  | h,[] => some h
  | h,r :: rest => do
    let t ← step k run slot ms h r
    execute k run slot ms t rest

inductive Executed (k : Kind) (semantics : Semantics) (slot : Slot) (ms : Registry) :
    World → List Row → World → Prop where
  | nil : Executed k semantics slot ms h [] h
  | cons : Step k semantics slot ms h r t → Executed k semantics slot ms t rest u →
      Executed k semantics slot ms h (r :: rest) u

theorem executed (sound : Sound run semantics) (ok : execute k run slot ms h rows = some u) :
    Executed k semantics slot ms h rows u := by
  induction rows generalizing h with
  | nil => cases ok;exact .nil
  | cons r rest ih =>
    rw [execute] at ok
    obtain ⟨t,first,next⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped sound first) (ih next)

def check (k : Kind) (run : Runner) (p : Program) : Bool :=
  match begin p.localFields with
  | none => false
  | some (slot,x) => (execute k run slot x.methods x.heap p.rows).isSome

def Verified (k : Kind) (semantics : Semantics) (p : Program) :=
  ∃ slot x t, Began p.localFields slot x ∧ Executed k semantics slot x.methods x.heap p.rows t

theorem verified (sound : Sound run semantics) (ok : check k run p = true) :
    Verified k semantics p := by
  unfold check at ok
  split at ok
  next => cases ok
  next slot x ready =>
    cases hit : execute k run slot x.methods x.heap p.rows with
    | none => rw [hit] at ok;cases ok
    | some t => exact ⟨slot,x,t,began ready,executed sound hit⟩

end JsProof.Test262.RegExpProtocol
