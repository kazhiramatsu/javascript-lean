import TestNegativeTargetsGrammar

/-! An exact fragment of complete expression statements. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Targets

private def notSpace : T → Bool
  | .space => false
  | _ => true

private def barrier : T → Bool
  | .barrier => true
  | _ => false

private def directive (strict : Bool) (ts : List T) : Option (List T) :=
  if strict then
    match ts with
    | .directive :: .semi :: .barrier :: rest => some rest
    | _ => none
  else some ts

private def sentinel : List T → List T
  | .sentinel :: .lp :: .rp :: .semi :: rest => rest.dropWhile barrier
  | ts => ts

private def decl : List T → List T
  | .constKw :: .atom .name :: .assign .ordinary :: .lc :: .rc :: .semi :: rest =>
    rest.dropWhile barrier
  | ts => ts

def isolate (strict : Bool) (ts : List T) : Option (List T) := do
  let rest ← directive strict (ts.filter notSpace)
  let stmt := decl (sentinel (rest.dropWhile barrier))
  let .semi :: rev ← some (stmt.reverse.dropWhile barrier) | none
  return rev.reverse

structure Covered (ts : List T) where
  kind : Computation
  spelling : Enclosed ts kind

def cover : (ts : List T) → Option (Covered ts)
  | [.atom .name, .assign _, .atom _] => some ⟨_, .assignment⟩
  | [.atom _, .comma, .atom .name, .assign _, .atom _] => some ⟨_, .comma⟩
  | [.atom _, .question, .atom _, .colon, .atom _] => some ⟨_, .conditional⟩
  | [.atom .name, .arrow, .atom _] => some ⟨_, .arrowSingle⟩
  | [.lp, .atom .name, .rp, .arrow, .atom _] => some ⟨_, .arrowOne⟩
  | [.lp, .rp, .arrow, .atom _] => some ⟨_, .arrowNone⟩
  | [.lp, .rp, .arrow, .lc, .rc] => some ⟨_, .arrowBlock⟩
  | [.lp, .rp, .arrow, .lp, .lc, .rc, .rp] => some ⟨_, .arrowObject⟩
  | [.asyncKw, .atom .name, .arrow, .atom _] => some ⟨_, .asyncArrow .arrowSingle⟩
  | [.asyncKw, .lp, .atom .name, .rp, .arrow, .atom _] => some ⟨_, .asyncArrow .arrowOne⟩
  | [.asyncKw, .lp, .rp, .arrow, .atom _] => some ⟨_, .asyncArrow .arrowNone⟩
  | [.asyncKw, .lp, .rp, .arrow, .lc, .rc] => some ⟨_, .asyncArrow .arrowBlock⟩
  | [.asyncKw, .lp, .rp, .arrow, .lp, .lc, .rc, .rp] => some ⟨_, .asyncArrow .arrowObject⟩
  | [.lc, .rc] => some ⟨_, .object⟩
  | [.fn, .lp, .rp, .lc, .rc] => some ⟨_, .fn⟩
  | [.fn, .star, .lp, .rp, .lc, .rc] => some ⟨_, .generator⟩
  | [.asyncKw, .fn, .lp, .rp, .lc, .rc] => some ⟨_, .asyncFn⟩
  | [.asyncKw, .fn, .star, .lp, .rp, .lc, .rc] => some ⟨_, .asyncGen⟩
  | [.classKw, .lc, .rc] => some ⟨_, .classValue⟩
  | _ => none

structure View (ts : List T) where
  target : Target
  spelling : Spelling ts target

def direct : (ts : List T) → Option (View ts)
  | [.atom _] => some ⟨_, .atom⟩
  | [.atom .name, .dot, .atom .name] => some ⟨_, .property⟩
  | [.atom .name, .optional, .atom .name] => some ⟨_, .optional⟩
  | [.atom .name, .lp, .rp] => some ⟨_, .call⟩
  | [.unary, .atom _] => some ⟨_, .unary⟩
  | [.sign, .atom _] => some ⟨_, .sign⟩
  | [.unary, .atom .name, .dot, .atom .name] => some ⟨_, .unaryMember⟩
  | [.atom .name, .update] => some ⟨_, .post⟩
  | [.update, .atom .name] => some ⟨_, .pre⟩
  | [.atom _, .sign, .atom _] => some ⟨_, .add⟩
  | [.atom _, .star, .atom _] => some ⟨_, .multiply⟩
  | [.atom _, .binary, .atom _] => some ⟨_, .binary⟩
  | [.construct, .atom .name] => some ⟨_, .construct⟩
  | [.construct, .atom .name, .lp, .rp] => some ⟨_, .constructCall⟩
  | _ => none

structure RightParen (ts : List T) where
  inside : List T
  closes : ts = inside ++ [.rp]

def closeParen : (ts : List T) → Option (RightParen ts)
  | [] => none
  | [.rp] => some ⟨[], rfl⟩
  | t :: rest => (closeParen rest).map fun r =>
    ⟨t :: r.inside, congrArg (List.cons t) r.closes⟩

def recognize : Nat → (ts : List T) → Option (View ts)
  | n + 1, .lp :: rest => do
    let r ← closeParen rest
    match cover r.inside with
    | some v => return ⟨_, .enclosed r.closes v.spelling⟩
    | none =>
      let v ← recognize n r.inside
      return ⟨_, .grouped r.closes v.spelling⟩
  | _, ts => direct ts

/-- The final assignment operator and a literal RHS, or a single update
    operator, specify the use. No barrier can be hidden within these tokens. -/
def cut (body : List T) : Option (Use × List T) :=
  match body.reverse with
  | .atom .literal :: .assign op :: lhs => some (.assign op, lhs.reverse)
  | .update :: lhs => some (.postfixUpdate, lhs.reverse)
  | _ =>
    match body with
    | .update :: rhs => some (.prefixUpdate, rhs)
    | _ => none

/-- A prefix or postfix operator may bind more tightly than its neighbours.
    In particular, ++x + y, x + y++, and -x++ may be perfectly valid.
    Only an atomic, member, call, optional, or fully grouped operand can
    be treated as the entire operand of an update in this fragment. -/
def unambiguous : Use → Target → Bool
  | .assign _, _ => true
  | _, .atom _ | _, .property | _, .call | _, .grouped _ | _, .computed .optional => true
  | _, _ => false

def subject (strict : Bool) (ts : List T) : Option (Use × List T) :=
  (isolate strict ts).bind cut

def readTarget (use : Use) (lhs : List T) : Option Target := do
  let v ← recognize lhs.length lhs
  if unambiguous use v.target then some v.target else none

theorem readTarget_sound {use lhs target} (h : readTarget use lhs = some target) :
    Spelling lhs target ∧ unambiguous use target = true := by
  unfold readTarget at h
  cases seen : recognize lhs.length lhs with
  | none => rw [seen] at h; cases h
  | some v =>
    rw [seen] at h
    change (if unambiguous use v.target then some v.target else none) = some target at h
    split at h
    · cases h; exact ⟨v.spelling, by assumption⟩
    · cases h

end JsProof.Test262.Negative.Targets
