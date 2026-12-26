import Test262RuntimeDynamic

/-! The expression fragment is pure. Assignment evaluates its left
reference first. Expressions with an effectful RHS have a dedicated
instruction so that the intermediate state cannot be lost. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Runtime

abbrev Answer (α : Type) := Option (Except Error α)

def exactSum (a b : Int) : Option Datum :=
  if (a + b).natAbs ≤ 9007199254740991 then some (.integer (a + b)) else none

theorem exactSum_iff {a b v} : exactSum a b = some v ↔
    (a + b).natAbs ≤ 9007199254740991 ∧ v = .integer (a + b) := by
  unfold exactSum
  by_cases h : (a + b).natAbs ≤ 9007199254740991
  · rw [ite_eq_left h, Option.some.injEq, eq_comm, and_iff_right h]
  · rw [ite_eq_right h]; simp [h]

def evalExpr (s : State) : Expr → Answer Datum
  | .literal v => some (.ok v)
  | .ref x => some (get s x)
  | .first x =>
    match get s x with
    | .error e => some (.error e)
    | .ok (.singleton n) => some (.ok (.integer n))
    | _ => none
  | .plus x n =>
    match get s x with
    | .error e => some (.error e)
    | .ok (.integer a) => (exactSum a n).map Except.ok
    | _ => none

def tests (s : State) : List Condition → Answer Bool
  | [] => some (.ok true)
  | c :: cs =>
    match evalExpr s c.lhs with
    | none => none
    | some (.error e) => some (.error e)
    | some (.ok v) => if v == .integer c.rhs then tests s cs else some (.ok false)

theorem shortCircuit {s : State} {c : Condition} {v : Datum} {cs : List Condition}
    (result : evalExpr s c.lhs = some (.ok v)) (different : (v == .integer c.rhs) = false) :
    tests s (c :: cs) = some (.ok false) := by
  simp [tests, result, different]

def afterValue (s : State) (e : Expr) (k : Datum → Option Outcome) : Option Outcome := do
  match ← evalExpr s e with
  | .ok v => k v
  | .error err => return abrupt s err

def step (strict : Bool) (s : State) : Op → Option Outcome
  | .declare b none =>
    if b.kind == .variable || b.kind == .functionDecl then some (normal s)
    else initializeSlot s b .undef
  | .declare b (some e) => afterValue s e (initializeSlot s b)
  | .observe e => afterValue s e (fun _ => some (normal s))
  | .set x rhs =>
    let base := resolve s x
    afterValue s rhs (put strict s base x)
  | .global x y n =>
    let base := resolve s x
    let s' := writeGlobal s y (.integer n)
    put strict s' base x (.integer n)
  | .raise cs error => do
    match ← tests s cs with
    | .error e => return abrupt s e
    | .ok run => return if run then abrupt s error else normal s
  | .dynamic direct text =>
    if Dynamic.rejects s direct strict text then some (abrupt s .syntaxError) else none
  | .enter bs =>
    if s.localFrame.isNone then some (normal { s with localFrame := some (allocate bs) }) else none
  | .leave =>
    if s.localFrame.isSome then some (normal { s with localFrame := none }) else none

theorem dynamic_iff {s : State} {strict direct text r} :
    step strict s (.dynamic direct text) = some r ↔
      Dynamic.SyntaxError s direct strict text ∧ r = abrupt s .syntaxError := by
  rw [← Dynamic.rejects_iff]
  cases h : Dynamic.rejects s direct strict text <;> simp [step, h, eq_comm]

theorem tdz_initializer {s : State} {b : Binding} (strict : Bool) (n : Int)
    (uninitialized : get s b.name = .error .reference) :
    step strict s (.declare b (some (.plus b.name n))) = some (abrupt s .reference) := by
  simp [step, afterValue, evalExpr, uninitialized]

theorem write_then_throw {s : State} {x : String} (n : Int) (h : resolve s x = .unresolvable) :
    ∃ after, step true s (.global x x n) = some (abrupt after .reference) ∧
      resolve after x = .globalObject ∧ get after x = .ok (.integer n) := by
  refine ⟨writeGlobal s x (.integer n), saved_reference h _, resolves_after_write h _, ?_⟩
  rw [get, resolves_after_write h, locate, global_write]

theorem assignment_uses_saved_reference {s : State} {x y : String} {n : Int} {strict : Bool} :
    step strict s (.global x y n) =
      put strict (writeGlobal s y (.integer n)) (resolve s x) x (.integer n) := rfl

theorem leave_restores {s : State} (strict : Bool) (bs : List Binding) (h : s.localFrame = none) :
    ∃ inner, step strict s (.enter bs) = some (normal inner) ∧
      step strict inner .leave = some (normal s) := by
  cases s
  simp only at h
  subst_vars
  exact ⟨_, rfl, rfl⟩

end JsProof.Test262.Runtime
