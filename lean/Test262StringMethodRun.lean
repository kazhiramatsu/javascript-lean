import Test262StringOperators

/-! Whole assertion sequences. The origin of the captured method and
that of the expected TypeError are resolved independently. Observable
results do not depend on any particular fresh Symbol identity. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMethod
open Objects StringHome
open Values (Text Datum)
open BigIntMethod (Origin)

inductive Use where
  | direct (m : Member) (boxed : Bool) (s : Text)
  | apply (x : Argument)
  | op (mode : Operator) (left : Text) (right : Operand)
  deriving Repr, Lean.ToExpr

def actual (boxed : Bool) (s : Text) : Objects.Value :=
  if boxed then .object receiver else .primitive (.text s)

def Use.run (r : Ref) (i : SymbolId) : Use → Option Reply
  | .direct m boxed s => do
    let h := world (wrapper s) (some s)
    let ref : Ref := ⟨.current,m⟩
    guard ((BoxedBrand.Receiver.string s).valid && sees h receiver m.name ref.id)
    return invoke ref h (actual boxed s)
  | .apply x => if x.valid then some (x.apply r i) else none
  | .op mode left right => combine r mode left right

inductive Executes (r : Ref) : Use → Reply → Prop where
  | direct : (BoxedBrand.Receiver.string s).valid = true →
      (∀ call : Calls BoxedBrand.Slots, Get call (world (wrapper s) (some s)) receiver
        (PrimitiveHome.key m.name) (actual boxed s) 3
        (.normal (.object (Ref.mk .current m).id),world (wrapper s) (some s))) →
      Executes r (.direct m boxed s)
        (invoke ⟨.current,m⟩ (world (wrapper s) (some s)) (actual boxed s))
  | apply : x.valid = true → Linked x.heap r → (∀ i, x.apply r i = out) →
      Executes r (.apply x) out
  | op : Converted r mode left right out → Executes r (.op mode left right) out

theorem executes (ok : Use.run r i x = some out) : Executes r x out := by
  cases x with
  | direct m boxed s =>
    rw [Use.run] at ok
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    unfold guard at hit
    split at hit
    next valid =>
      rw [Bool.and_eq_true] at valid
      exact .direct valid.1 (observes valid.2 _)
    next => cases hit
  | apply a =>
    rw [Use.run] at ok
    split at ok
    next valid =>
      cases ok
      exact .apply valid (linked a.node a.data r) (fun j => symbol_independent r a j i)
    next => cases ok
  | op => exact .op (converted ok)

inductive Expected where
  | text (units : Text)
  | typeError (origin : Origin)
  deriving Repr, Lean.ToExpr

def Expected.matches (out : Reply) : Expected → Bool
  | .text units => decide (out.1 = .normal (.primitive (.text units)))
  | .typeError origin =>
    match out.1 with
    | .throwValue (.object i) => sees out.2 i "constructor" (error origin) &&
        sees out.2 (offset origin) "TypeError" (error origin)
    | _ => false

inductive Observed (out : Reply) : Expected → Prop where
  | text : out.1 = .normal (.primitive (.text s)) → Observed out (.text s)
  | typeError : out.1 = .throwValue (.object i) →
      Read out.2 i "constructor" (error origin) 3 →
      Read out.2 (offset origin) "TypeError" (error origin) 3 →
      Observed out (.typeError origin)

theorem observed {expected : Expected} (ok : expected.matches out = true) :
    Observed out expected := by
  cases expected with
  | text => exact .text (of_decide_eq_true ok)
  | typeError origin =>
    rw [Expected.matches] at ok
    split at ok
    next hit =>
      rw [Bool.and_eq_true] at ok
      exact .typeError hit (observes ok.1 _) (observes ok.2 _)
    next => cases ok

structure Assertion where
  use : Use
  expected : Expected
  deriving Repr, Lean.ToExpr

def Assertion.check (r : Ref) (a : Assertion) : Bool :=
  match a.use.run r 0 with
  | some out => a.expected.matches out
  | none => false

def Assertion.Holds (r : Ref) (a : Assertion) : Prop :=
  ∃ out, Executes r a.use out ∧ Observed out a.expected

theorem holds (a : Assertion) (ok : a.check r = true) : a.Holds r := by
  rw [Assertion.check] at ok
  cases hit : a.use.run r 0 with
  | none => rw [hit] at ok;cases ok
  | some out =>
    rw [hit] at ok
    exact ⟨out,executes hit,observed ok⟩

structure Program where
  alias : Ref
  tests : List Assertion
  deriving Repr, Lean.ToExpr

def check (p : Program) := !p.tests.isEmpty && p.tests.all (Assertion.check p.alias)

def Verified (p : Program) : Prop :=
  p.tests.isEmpty = false ∧ (∀ node s, Linked (world node s) p.alias) ∧
  BigIntMethod.Visits (Assertion.Holds p.alias) p.tests

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1,fun node s => linked node s p.alias,BigIntMethod.all holds ok.2⟩

end JsProof.Test262.StringMethod
