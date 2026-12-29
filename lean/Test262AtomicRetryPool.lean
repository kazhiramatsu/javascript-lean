import Test262AsyncAtomicLocationIndex

/-!
Abstract state of two once-only blocking agents, projected at notifications and registrations. An absent registration is a legal reason for another zero result. The separate no-waiter program makes no retry calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

inductive Mode where
  | shared
  | split (view : View)
  deriving Lean.ToExpr, DecidableEq, Repr

def Mode.view : Mode → View
  | .shared => .cells
  | .split v => v

def Mode.key : Mode → Agent → Nat
  | .shared, _ => 0
  | .split v, x => AsyncAtomicLocation.point v x

/-- The final successful notification sends the second report. In between
the two successful calls the second agent may still be preempted. -/
inductive Pool where
  | empty
  | single (x : Agent)
  | pair (first : Agent)
  | sent (first : Agent) (waiting : Bool)
  | done (first : Agent)
  deriving Lean.ToExpr, DecidableEq, Repr

def Pool.live : Pool → Bool
  | .done _ => false
  | _ => true

def Pool.queue : Pool → List Agent
  | .single x => [x]
  | .pair x => [x,x.other]
  | .sent x true => [x.other]
  | _ => []

def Pool.sentList : Pool → List Agent
  | .sent x _ => [x]
  | .done x => [x,x.other]
  | _ => []

def Pool.insert (x : Agent) : Pool → Option Pool
  | .empty => some (.single x)
  | .single y => if x = y then none else some (.pair y)
  | .sent y false => if x = y then none else some (.sent y true)
  | _ => none

/-- The shared-key program first wakes one and then uses the omitted count.
The split-key program selects B and then A, both with omitted count. -/
def Mode.request : Mode → Pool → Nat × Count
  | .shared, .sent _ _ => (0,.unlimited)
  | .shared, _ => (0,.finite 1)
  | .split v, .sent _ _ => (AsyncAtomicLocation.point v .a,.unlimited)
  | .split v, _ => (AsyncAtomicLocation.point v .b,.unlimited)

def Pool.grant (m : Mode) : Pool → Option (Agent × Pool)
  | .single x => if m = .shared ∨ x = .b then some (x,.sent x false) else none
  | .pair x =>
    let first := if m = .shared then x else .b
    some (first,.sent first true)
  | .sent x true => if m = .shared ∨ x = .b then some (x.other,.done x) else none
  | _ => none

def Pool.Valid (m : Mode) : Pool → Prop
  | .sent x _ | .done x => m = .shared ∨ x = .b
  | _ => True

inductive Command where
  | park (x : Agent)
  | miss
  | wake (x : Agent)
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Move (m : Mode) : Pool → Command → Pool → Prop where
  | park : p.insert x = some q → Move m p (.park x) q
  | miss : p.live = true → p.grant m = none → Move m p .miss p
  | wake : p.grant m = some (x,q) → Move m p (.wake x) q

inductive Steps (m : Mode) : Pool → List Command → Pool → Prop where
  | nil : Steps m p [] p
  | cons : Move m p c q → Steps m q rest r → Steps m p (c::rest) r

theorem Move.valid (ok : Move m p c q) (good : p.Valid m) : q.Valid m := by
  cases ok with
  | park ins =>
    rename_i x
    cases p <;> try cases ins
    all_goals try trivial
    all_goals rename_i y
    all_goals first
      | cases x <;> cases y <;> cases ins <;> trivial
      | rename_i z; cases x <;> cases y <;> cases z <;> cases ins <;> exact good
  | miss => exact good
  | wake grant =>
    cases p <;> try cases grant
    case single x => cases x <;> cases m <;> cases grant <;> first | exact .inl rfl | exact .inr rfl
    case pair.refl x => cases m <;> first | exact .inl rfl | exact .inr rfl
    case sent x b => cases b <;> cases x <;> cases m <;> cases grant <;> exact good

theorem Steps.valid (ok : Steps m p cs q) (good : p.Valid m) : q.Valid m := by
  induction ok with
  | nil => exact good
  | cons one _ ih => exact ih (one.valid good)

end JsProof.Test262.AtomicRetry
