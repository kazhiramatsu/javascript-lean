import Test262DynamicFunctionCreate

/-! Assertions run only after the constructor and any catch block.
Public claims record an actual call derivation or read the current
binding. In particular, a pre-throw write is visible to later claims. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicFunction
open Objects.DynamicFunction

inductive Expect where
  | scalar (v : Scalar) | current | truth
  deriving Repr, Lean.ToExpr

inductive Guarded where
  | normal | syntaxError | thrown (v : Scalar)
  deriving Repr, Lean.ToExpr

inductive Query where
  | constructor | member
  | assigned (key : String) (value : Scalar)
  | result (args : List Argument) (want : Expect)
  deriving Repr, Lean.ToExpr

structure Program where
  definitions : Environment
  variableName : String
  builder : Builder
  outcome : Guarded
  checks : List Query
  hoisted : List String
  deriving Repr, Lean.ToExpr

def start (p : Program) : Trace := ⟨p.definitions ++ p.hoisted.map (·,missing),[]⟩

def observed : Expect → Returned → Bool
  | .scalar a,.value (.primitive b) => decide (a.value = b.value)
  | .current,.global i => i == globalId
  | .truth,.value (.primitive p) => p.value.truth
  | .truth,_ => true
  | _,_ => false

def accepted : Guarded → Creation → Bool
  | .normal,.created _ | .syntaxError,.syntaxError => true
  | .thrown e,.thrown v => decide (e.value = v.value)
  | _,_ => false

def readBinding (s : Trace) (x : String) : Option Values.Datum := do
  let .primitive v ← s.bindings.lookup x | none
  return v.value

def runQuery (r : Creation) (s : Trace) : Query → Option Trace
  | .assigned x v => do
    guard (decide ((← readBinding s x) = v.value))
    return s
  | .constructor => do
    let .created f := r | none
    let _ ← constructor f
    return s
  | .member => do
    let .created f := r | none
    let (.normal true,_) ← member f | none
    return s
  | .result args want => do
    let .created f := r | none
    let (.ok v,t) ← invoke f s args | none
    guard (observed want v)
    return t

inductive Valid (r : Creation) (s : Trace) : Query → Trace → Prop where
  | assigned : readBinding s x = some v.value → Valid r s (.assigned x v) s
  | constructor : r = .created f → constructor f = some (install f) → Valid r s .constructor s
  | member : r = .created f → Objects.HasInstance.ResultOf FunctionInstance.ops (install f)
      (.object FunctionGate.functionId) (.object dynamicId) (.normal true,install f) →
      Valid r s .member s
  | result : r = .created f → Called f s args v t → observed want v = true →
      Valid r s (.result args want) t

theorem query_iff {r s q t} : runQuery r s q = some t ↔ Valid r s q t := by
  constructor
  · intro ok
    cases q with
    | assigned x v =>
      rw [runQuery] at ok
      obtain ⟨a,read,rest⟩ := Objects.Assign.bind_some_iff.mp ok
      obtain ⟨same,done⟩ := DescriptorScripts.guard_then.mp rest
      cases done
      cases of_decide_eq_true same
      exact .assigned read
    | constructor =>
      cases r with
      | created f =>
        rw [runQuery] at ok
        rw [constructor_lookup] at ok; cases ok
        exact .constructor rfl (constructor_lookup f)
      | _ => cases ok
    | member =>
      cases r with
      | created f =>
        rw [runQuery] at ok
        rw [member_result] at ok; cases ok
        exact .member rfl (in_realm f)
      | _ => cases ok
    | result args want =>
      cases r with
      | created f =>
        rw [runQuery] at ok
        obtain ⟨⟨result,_⟩,called,rest⟩ := Objects.Assign.bind_some_iff.mp ok
        cases result with
        | abrupt => cases rest
        | ok =>
          obtain ⟨yes,done⟩ := DescriptorScripts.guard_then.mp rest
          cases done
          exact .result rfl (invoke_iff.mp called) yes
      | _ => cases ok
  · intro proof
    cases proof with
    | assigned read =>
      rw [runQuery,read]
      exact DescriptorScripts.guard_then.mpr ⟨decide_eq_true rfl,rfl⟩
    | constructor eq _ => cases eq; rfl
    | member eq _ => cases eq; rfl
    | result eq called done =>
      cases eq
      rw [runQuery]
      exact Objects.Assign.bind_some_iff.mpr ⟨_,invoke_iff.mpr called,
        DescriptorScripts.guard_then.mpr ⟨done,rfl⟩⟩

def run (r : Creation) (s : Trace) : List Query → Option Trace
  | [] => some s
  | q :: rest => do run r (← runQuery r s q) rest

inductive Sequence (r : Creation) : Trace → List Query → Trace → Prop where
  | done : Sequence r t [] t
  | next : Valid r s q t → Sequence r t rest u → Sequence r s (q::rest) u

theorem run_iff {r s qs t} : run r s qs = some t ↔ Sequence r s qs t := by
  induction qs generalizing s with
  | nil =>
    constructor
    · intro ok; cases ok;exact .done
    · intro ok; cases ok;rfl
  | cons q rest ih =>
    rw [run,Option.bind_eq_bind,Objects.Assign.bind_some_iff]
    constructor
    · rintro ⟨u,first,tail⟩
      exact .next (query_iff.mp first) (ih.mp tail)
    · intro ok;cases ok with
      | next first tail => exact ⟨_,query_iff.mpr first,ih.mpr tail⟩

def check (p : Program) : Bool := Id.run do
  let some (r,t) := construct allow (start p) p.builder | return false
  return accepted p.outcome r && (run r t p.checks).isSome

def Verified (p : Program) := ∃ r t u, Created (start p) p.builder r t ∧
    accepted p.outcome r = true ∧ Sequence r t p.checks u

theorem check_iff {p : Program} : check p = true ↔ Verified p := by
  unfold check
  constructor
  · intro ok
    cases result : construct allow (start p) p.builder with
    | none => rw [result] at ok; cases ok
    | some pair =>
      obtain ⟨r,t⟩ := pair
      rw [result] at ok
      obtain ⟨yes,done⟩ := Bool.and_eq_true_iff.mp ok
      cases finish : run r t p.checks with
      | none => rw [finish] at done;cases done
      | some u => exact ⟨r,t,u,construct_iff.mp result,yes,run_iff.mp finish⟩
  · rintro ⟨r,t,u,proof,yes,done⟩
    rw [construct_iff.mpr proof]
    change (accepted p.outcome r && (run r t p.checks).isSome) = true
    rw [yes,run_iff.mpr done]
    rfl

end JsProof.Test262.DynamicFunction
