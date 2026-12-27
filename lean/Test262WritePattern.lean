import Test262WriteOrder

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write

/-!
The containing pattern chooses when to resolve each operand. These
rules handle nested patterns and the top-level assignment expression.
-/

def writeDefault (strict : Bool) (x : String) (init : Expr) (v : Value) : Action Unit := do
  let r ← resolve strict x
  let value ← choose (.bind x) init v
  put value r

def write : Bool → Nat → BindValue
  | _, 0, _, _ => unsupported
  | strict, _+1, .bind x, v => do put v (← resolve strict x)
  | strict, _+1, .fallback (.bind x) init, v => writeDefault strict x init v
  | strict, n+1, .fallback pat init, v => do write strict n pat (← choose pat init v)
  | strict, n+1, .array items, v => do consume strict (write strict n) items (← acquire v)
  | strict, n+1, .object items, v =>
    match v with
    | .undef | .null => failWith .typeError
    | _ => properties strict (write strict n) v items []
  | _, _+1, _, _ => unsupported

def pattern (strict : Bool) := write strict 24

theorem resolved {s : State} {strict x r} (h : reference s strict x = some r) :
    (resolve strict x).run s = some (.ok r,s) := by
  change (need (reference s strict x)).run s = _
  rw [h]
  rfl

theorem assigned {s : State} {strict x r} (h : reference s strict x = some r)
    (v : Value) (n : Nat) :
    (write strict (n+1) (.bind x) v).run s = (put v r).run s := by
  rw [write,normal_bind (resolved h)]

theorem present_skip {s : State} {strict x r} (h : reference s strict x = some r)
    (v : Value) (present : v ≠ .undef) (init : Expr) :
    (writeDefault strict x init v).run s = (put v r).run s := by
  rw [writeDefault,normal_bind (resolved h),present_no_default _ _ _ present]
  rfl

theorem saved_destination {s : State} {strict x r v u init} (h : reference s strict x = some r)
    (ready : (expression x init).run s = some (.ok v,u)) :
    (writeDefault strict x init .undef).run s = (put v r).run u := by
  rw [writeDefault,normal_bind (resolved h),missing_chooses,targetName,normal_bind ready]

theorem failed_initializer {s : State} {strict x r e u init} (h : reference s strict x = some r)
    (failed : (expression x init).run s = some (.error e,u)) :
    (writeDefault strict x init .undef).run s = some (.error e,u) := by
  rw [writeDefault,normal_bind (resolved h),missing_chooses,targetName]
  exact abrupt_bind failed _

-- The value of an assignment expression is the same reference or
-- primitive supplied on its right, including when the pattern is empty.
def assign (strict : Bool) (p : Pattern) (rhs : Expr) : Action Value := do
  let value ← expression "" rhs
  pattern strict p value
  return value

theorem assign_normal_iff {strict p rhs s result t} :
    (assign strict p rhs).run s = some (.ok result,t) ↔
    ∃ u, (expression "" rhs).run s = some (.ok result,u) ∧
      (pattern strict p result).run u = some (.ok (),t) := by
  rw [assign, bind_normal_iff]
  constructor
  · rintro ⟨v,u,evaluated,tail⟩
    obtain ⟨_,w,done,last⟩ := bind_normal_iff.mp tail
    change some (Except.ok v,w) = some (.ok result,t) at last
    cases last
    exact ⟨u,evaluated,done⟩
  · rintro ⟨u,right,left⟩
    exact ⟨_,_,right,bind_normal_iff.mpr ⟨(),t,left,rfl⟩⟩

theorem assign_abrupt {strict p rhs s v u e t}
    (got : (expression "" rhs).run s = some (.ok v,u))
    (bad : (pattern strict p v).run u = some (.error e,t)) :
    (assign strict p rhs).run s = some (.error e,t) := by
  rw [assign,normal_bind got]
  exact abrupt_bind bad _

end JsProof.Test262.Destructuring.Write
