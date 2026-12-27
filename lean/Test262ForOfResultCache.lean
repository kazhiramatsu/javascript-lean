import Test262ForOfResultValue

/-!
Invocation uses the immutable method saved in the Iterator Record.
A body may install a new throwing getter on the iterator. This descriptor
is visible to a fresh property read, and invisible to the cached call.
The forwarded method on the proxy iterator ignores the receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.ResultAccess
inductive Method where
  | shift
  | conditional (value : Scalar)
  deriving DecidableEq, Lean.ToExpr

inductive Property where
  | own (m : Method)
  | forwarded (m : Method)
  | getter (m : Method)
  | trap (error : Fault)
  deriving DecidableEq, Lean.ToExpr

inductive Command where
  | empty
  | fail (e : Fault)
  | count
  | compare (expected : Nat) (replace : Option Fault)
  deriving DecidableEq, Lean.ToExpr

inductive Expect where
  | throws
  | noChecks
  | count (loops : Nat)
  | cache (loops loads : Nat)
  deriving DecidableEq, Lean.ToExpr

structure Trial where
  method : Property
  first : Shape
  body : Command
  expect : Expect
  deriving DecidableEq, Lean.ToExpr

structure State where
  slot : Property
  next : Shape
  x : Scalar := .undef
  i : Nat := 0
  loads : Nat := 0
  trace : List Event := []
  values : List Scalar := []
  deriving DecidableEq

def State.log (s : State) (e : Event) : State := {s with trace := s.trace ++ [e]}

def Trial.start (t : Trial) (prior : Scalar) : State :=
  {slot := t.method,next := t.first,x := prior}

/-- This lookup is part of the creation of the Iterator Record. -/
def load (s : State) : Except Fault Method × State :=
  match s.slot with
  | .own m => (.ok m,s.log (.fetchNext .direct))
  | .forwarded m => (.ok m,s.log (.fetchNext .trap))
  | .getter m => (.ok m,{s.log (.fetchNext .getter) with loads := s.loads+1})
  | .trap e => (.error e,s.log (.fetchNext .getter))

def result (m : Method) (s : State) : Shape × State :=
  let u := s.log .callNext
  match m with
  | .shift => (s.next,{u with next := final})
  | .conditional value =>
    if s.i = 0 then (.ordinary (.data (flag false)) (.data value),u)
    else (.ordinary (.data (flag true)) .absent,u)

def call (m : Method) (s : State) : Pull × State :=
  let (shape,t) := result m s
  let (out,events) := extract shape
  (out,{t with trace := t.trace ++ events})

def replace (fault : Option Fault) (s : State) : State :=
  match fault with
  | none => s
  | some e => {s.log .redefine with slot := .trap e}

def State.bump (s : State) := {s with i := s.i+1}

def body (cmd : Command) (value : Scalar) (s : State) : Exit × State :=
  let t := {s.log (.assign value) with x := value}
  match cmd with
  | .empty => (blank,t)
  | .fail e => (.raised e,t)
  | .count => (.normal (some (.num t.i)),t.bump)
  | .compare expected replacement =>
    let u := {t with values := t.values ++ [value]}
    if Harness.same value.datum (Completions.Scalar.num expected).datum then
      (.normal (some (.num u.i)),(replace replacement u).bump)
    else (.raised (.test none),u)

def engine (m : Method) (cmd : Command) : Engine State where
  pull := call m
  body := body cmd
  cleanup := {
    get := fun s => (.absent,s.log .getReturn)
    call := fun s => (.thrown .typeError,s) }

/-- Replacing a descriptor can alter a later lookup, but not the
behavior of a method already in an Iterator Record. -/
theorem captured (m : Method) (s : State) (e : Fault) :
    (call m (replace (some e) s)).1 = (call m s).1 ∧
    (call m (replace (some e) s)).2.loads = s.loads ∧
    (load (replace (some e) s)).1 = .error e := by
  cases m with
  | shift => exact ⟨rfl,rfl,rfl⟩
  | conditional v =>
    refine ⟨?_,?_,rfl⟩
    · unfold call result
      dsimp only [replace,State.log]
      by_cases h : s.i = 0 <;> simp only [h, ite_true, ite_false]
    unfold call result
    dsimp only [replace,State.log]
    by_cases h : s.i = 0 <;> simp only [h, ite_true, ite_false]

theorem slot_ignored (m : Method) (s : State) (other : Property) :
    (call m {s with slot := other}).1 = (call m s).1 := by
  cases m with
  | shift => rfl
  | conditional v =>
    unfold call result
    dsimp only [State.log]
    by_cases h : s.i = 0 <;> simp only [h, ite_true, ite_false]

theorem conditional_done (s : State) (v : Scalar) :
    (call (.conditional v) s.bump).1 = .done ∧
    (call (.conditional v) s.bump).2.trace = (s.trace ++ [.callNext]) ++ [.done .direct] :=
  ⟨rfl,rfl⟩

theorem ordinary_first (s : State) (v : Scalar) :
    (call (.conditional v) {s with i := 0}).1 = .item v := rfl

theorem forwarding (s : State) (m : Method) :
    load {s with slot := .forwarded m} =
      (.ok m,{s.log (.fetchNext .trap) with slot := .forwarded m}) := rfl

end JsProof.Test262.ForOf.ResultAccess
