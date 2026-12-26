
import Test262Async

/-!
Closed destructuring values for ECMA-262 (2025) §§13.15, 14.3, 14.7.
The reader admits only data properties, literal defaults, ordinary arrays
and an optional native inner generator whose yields are all undefined.
Missing and elided array elements have the same observable read here.
No computed prototype, accessor or proxy can participate in binding.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen
open Values

inductive Item where
  | scalar (v : Datum)
  | array (entries : List Item)
  | object (properties : List (String × Item))
  | inner
  deriving Repr, Lean.ToExpr

inductive Default where
  | literal (v : Item)
  | unresolved
  deriving Repr, Lean.ToExpr

inductive Pattern where
  | assign (name : String)
  | init (target : Pattern) (fallback : Default)
  | array (entries : List (Option Pattern)) (rest : Option Pattern)
  | object (entries : List (String × Pattern))
  deriving Repr, Lean.ToExpr

inductive Fault where
  | typeError | referenceError | testError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Assertion where
  | same (name : String) (expected : Datum)
  | free (name : String)
  deriving Repr, Lean.ToExpr

inductive Body where
  | count (checks : List Assertion)
  | ret
  deriving Repr, Lean.ToExpr

inductive Observer where
  | count (expected : Nat)
  | rejects (expected : Fault)
  | rejectsAfter (n : Nat) (expected : Fault) (message : Text)
  | closed (expected : Bool)
  deriving Repr, Lean.ToExpr

inductive Form where
  | function | generator
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  form : Form
  pattern : Pattern
  items : List Item
  body : Body
  observer : Observer
  yields : Option Nat
  outer : List String
  delegated : Bool := false
  deriving Repr, Lean.ToExpr

-- Inner synchronous generator restricted to an arbitrary finite sequence
-- of bare yields. Expose whether exhaustion or IteratorClose stopped it.
inductive Cursor where
  | suspended (remaining : Nat)
  | finished | closed
  deriving Repr, DecidableEq

def Cursor.next : Cursor → Bool × Cursor
  | .suspended (n+1) => (false,.suspended n)
  | .suspended 0 => (true,.finished)
  | .finished => (true,.finished)
  | .closed => (true,.closed)

def Cursor.take : Cursor → Nat → Cursor
  | c, 0 => c
  | c, k+1 =>
    let (done,next) := c.next
    if done then next else next.take k

def Cursor.close : Cursor → Cursor
  | .suspended _ => .closed
  | c => c

def Cursor.consume (c : Cursor) (count : Nat) (rest : Bool) : Cursor :=
  let after := c.take count
  if rest then
    match after with
    | .suspended _ => .finished
    | done => done
  else after.close

theorem Cursor.stopped (c : Cursor) (count : Nat) (rest : Bool) :
    (c.consume count rest).next.1 = true := by
  unfold consume
  cases c.take count <;> cases rest <;> rfl

theorem Cursor.early (remaining count : Nat) :
    (Cursor.suspended (remaining + count)).take count = .suspended remaining := by
  induction count with
  | zero => rfl
  | succ n ih => exact ih

theorem Cursor.early_closed (remaining count : Nat) :
    (Cursor.suspended (remaining + count)).consume count false = .closed := by
  unfold consume
  rw [early]
  rfl

theorem Cursor.rest_finishes (remaining count : Nat) :
    (Cursor.suspended (remaining + count)).consume count true = .finished := by
  unfold consume
  rw [early]
  rfl

structure Env where
  bindings : List (String × Item) := []
  cursor : Option Cursor := none
  deriving Repr

def undefined := Item.scalar .undef

def property (fields : List (String × Item)) (name : String) : Item :=
  ((fields.find? (fun p => p.1 == name)).map Prod.snd).getD undefined

inductive Matched where
  | bound (s : Env)
  | abrupt (reason : Fault) (s : Env)
  deriving Repr

abbrev Bind := Pattern → Item → Env → Option Matched

private def bindSeq (bind : Bind) (s : Env) (items : List Item)
    (rest : Option Pattern) : List (Option Pattern) → Option Matched
  | [] =>
    match rest with
    | none => some (.bound s)
    | some r => bind r (.array items) s
  | none :: ps => bindSeq bind s items.tail rest ps
  | some p :: ps => do
    match ← bind p (items.head?.getD undefined) s with
    | .abrupt e t => return .abrupt e t
    | .bound t => bindSeq bind t items.tail rest ps

private def bindFields (bind : Bind) (s : Env) (fields : List (String × Item)) :
    List (String × Pattern) → Option Matched
  | [] => some (.bound s)
  | (name,p) :: ps => do
    match ← bind p (property fields name) s with
    | .abrupt e t => return .abrupt e t
    | .bound t => bindFields bind t fields ps

def destructure : Nat → Bind
  | 0, _, _, _ => none
  | _+1, .assign name, x, s =>
    some (.bound { s with bindings := (name,x) :: s.bindings })
  | n+1, .init p d, x, s =>
    match x, d with
    | .scalar .undef, .unresolved => some (.abrupt .referenceError s)
    | .scalar .undef, .literal v => destructure n p v s
    | _, _ => destructure n p x s
  | n+1, .object ps, x, s =>
    match x with
    | .scalar .undef | .scalar .null => some (.abrupt .typeError s)
    | .object fields => bindFields (destructure n) s fields ps
    | _ => if ps.isEmpty then some (.bound s) else none
  | n+1, .array ps rest, x, s =>
    match x with
    | .array items => bindSeq (destructure n) s items rest ps
    | .inner => do
      -- Only elisions and bare rest identifiers can touch this iterator.
      -- All binding steps on this path are non-abrupt.
      guard (ps.all Option.isNone)
      match rest with
      | some (.assign _) | none => pure ()
      | _ => none
      let cursor ← s.cursor
      let remaining := match cursor with
        | .suspended k => k
        | _ => 0
      let next := cursor.consume ps.length rest.isSome
      let items := List.replicate remaining undefined
      bindSeq (destructure n) { s with cursor := some next } items rest ps
    | .scalar (.text _) =>
      -- An empty pattern or elisions cannot observe the code point values.
      if ps.all Option.isNone && rest.isNone then some (.bound s) else none
    | .scalar _ | .object _ => some (.abrupt .typeError s)

theorem init_undefined (fuel : Nat) (p : Pattern) (d : Item) (s : Env) :
    destructure (fuel+1) (.init p (.literal d)) undefined s =
      destructure fuel p d s := rfl

theorem init_null (fuel : Nat) (p : Pattern) (d : Default) (s : Env) :
    destructure (fuel+1) (.init p d) (.scalar .null) s =
      destructure fuel p (.scalar .null) s := rfl

theorem require_object (fuel : Nat) (ps : List (String × Pattern)) (s : Env) :
    destructure (fuel+1) (.object ps) (.scalar .null) s = some (.abrupt .typeError s) ∧
    destructure (fuel+1) (.object ps) undefined s = some (.abrupt .typeError s) :=
  ⟨rfl,rfl⟩

end JsProof.Test262.AsyncGen
