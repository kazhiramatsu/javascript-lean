import Test262SmDelegateRead

/-!
Method calls carry the actual argument list. A return method reached by IteratorClose has zero arguments, unlike an explicit delegated return. Failed argument checks cannot be used as evidence for an expected JavaScript throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClose
open Objects YieldDelegate
open Values (Text)
open GeneratorMeta (flag)

structure Counts where
  next : Nat := 0
  leave : Nat := 0
  raise : Nat := 0
  deriving Repr, Lean.ToExpr

def Counts.read (c : Counts) : Method → Nat
  | .next => c.next
  | .leave => c.leave
  | .raise => c.raise

def Counts.bump (c : Counts) : Method → Counts
  | .next => {c with next := c.next + 1}
  | .leave => {c with leave := c.leave + 1}
  | .raise => {c with raise := c.raise + 1}

theorem increment (c : Counts) (method : Method) :
    (c.bump method).read method = c.read method + 1 := by cases method <;> rfl

inductive Release where
  | fields (done : Bool) (value : Option Text)
  | raised (reason : Text)
  | primitive (n : Nat)
  | checked (want : Text)
  deriving Lean.ToExpr

structure Factory where
  counted : Bool
  throws : Bool
  release : Release
  deriving Lean.ToExpr

def string (s : Text) : V := .primitive (.text s)

def optional : Option Text → V
  | none => .undef
  | some x => string x

def returned (release : Release) (args : List V) (c : Counts) :
    Option (Response × Counts) := do
  let after := c.bump .leave
  match release with
  | .raised why => pure (.error (.user (string why)),after)
  | .primitive n => pure (.ok (.primitive (.number (.ofNat n))),after)
  | .fields .. => pure (.ok (.object 7),after)
  | .checked expected =>
    let [v] := args | none
    guard (HarnessSelf.equal v (string expected))
    pure (.ok (.object 7),after)

def fetched (release : Release) : Field → Option V
  | .done =>
    match release with
    | .fields b _ => some (flag b)
    | .checked .. => some (flag true)
    | _ => none
  | .value =>
    match release with
    | .fields _ x => some (optional x)
    | .checked .. => some .undef
    | _ => none
  | _ => none

/-- Result IDs 6 and 7 are request-local since no identity comparison
    crosses requests. The body only compares own data fields and counters. -/
def host (f : Factory) : Host Counts
  | s,.get 0 .iterator => some (.ok (.object 1),s)
  | s,.call .iterator 0 (.object 1) [] => some (.ok (.object 2),s)
  | s,.get 2 .next => some (.ok (.object 3),s)
  | s,.get 2 .leave => some (.ok (.object 4),s)
  | s,.get 2 .raise => some (.ok (if f.throws then .object 5 else .undef),s)
  | s,.call (.method .next) 2 (.object 3) [.primitive .undef] =>
    some (.ok (.object 6),if f.counted then s.bump .next else s)
  | s,.call (.method .leave) 2 (.object 4) [v] => returned f.release [v] s
  | s,.call .close 2 (.object 4) [] => returned f.release [] s
  | s,.call (.method .raise) 2 (.object 5) [v] =>
    if f.throws then some (.error (.user v),s.bump .raise) else none
  | s,.get 6 .done => some (.ok (flag false),s)
  | s,.get 7 k => do pure (.ok (← fetched f.release k),s)
  | _,_ => none

theorem checked_arg {wanted v s out} :
    returned (.checked wanted) [v] s = some out ↔
      v = string wanted ∧ out = (.ok (.object 7),s.bump .leave) := by
  rw [returned]
  cases equal : HarnessSelf.equal v (string wanted) with
  | true =>
    have same := (HarnessSelf.same_iff ..).mp equal
    exact ⟨fun ok => ⟨same,Option.some.inj ok.symm⟩,fun ⟨_,eq⟩ => congrArg some eq.symm⟩
  | false =>
    constructor
    · intro bad;cases bad
    · rintro ⟨same,_⟩
      rw [(HarnessSelf.same_iff ..).mpr same] at equal;cases equal

end JsProof.Test262.SmClose
