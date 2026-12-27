import Test262SetterRun
import Test262SetterInstall

/-! A Script can exercise registered setters through a callback method,
or pass a named built-in as an opaque reference to an array search.
The latter profiles exclude callback invocation and dynamic evaluation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SetterScripts

abbrev Scalar := SearchScripts.Scalar
abbrev lexAll := AccessorScan.lexAll

inductive Expect where
  | check
  | same (negative : Bool) (value : Scalar)
  | bind (fresh : Bool) (name : String)
  | discard
  | throws (kind : SearchEffects.Fault)
  deriving Repr, Lean.ToExpr

inductive Intrinsic where
  | number
  | evaluator
  deriving Repr, Lean.ToExpr

def Intrinsic.name : Intrinsic → String
  | .number => "Number"
  | .evaluator => "eval"

inductive Statement where
  | ordinary (s : CallbackScripts.Statement)
  | observe (call : CallbackScripts.Call) (want : Expect)
  | define (p : Pair)
  | method (p : Method)
  | expose (target : String) (key : Objects.Key) (builtin : Intrinsic)
  | readArray (key : Objects.Key) (negative : Bool) (value : Scalar)
  | search (call : SearchEffects.Call) (negative : Bool) (value : Scalar)
  deriving Repr, Lean.ToExpr

def Statement.declaration : Statement → Option CallbackScripts.Statement
  | .ordinary (.declaration name fn) => some (.declaration name fn)
  | _ => none

def Statement.assertion : Statement → Bool
  | .ordinary s => CallbackScripts.asserts s
  | .observe _ .check | .observe _ (.same ..) | .observe _ (.throws ..)
  | .readArray .. | .search .. => true
  | _ => false

def Statement.lookup : Statement → Bool
  | .search .. => true
  | _ => false

def Statement.feature : Statement → Bool
  | .ordinary (.define _) | .define _ | .method _ => true
  | _ => false

def Statement.extra : Statement → Bool
  | .define _ | .method _ | .readArray .. => true
  | _ => false

def Statement.invokes : Statement → Bool
  | .observe .. => true
  | _ => false

def Statement.allowed (search : Bool) : Statement → Bool
  | .ordinary s => !CallbackScripts.usesCallback s
  | .search .. | .expose .. => search
  | .observe .. | .define .. | .method .. | .readArray .. => !search

def admitted (ss : List Statement) : Bool :=
  let search := ss.any Statement.lookup
  ss.all (Statement.allowed search) && ss.any Statement.feature && ss.any Statement.assertion &&
    (search || (ss.any Statement.invokes && ss.any Statement.extra))

private theorem allowed_at {ss : List Statement} {s : Statement} {mode : Bool}
    (ok : ss.all (Statement.allowed mode) = true) (present : s ∈ ss) : Statement.allowed mode s = true := by
  induction ss with
  | nil => cases present
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases present with
    | head => exact ok.1
    | tail _ member => exact ih ok.2 member

theorem search_excludes_callbacks {ss : List Statement} (ok : admitted ss = true)
    (search : ss.any Statement.lookup = true) (c : CallbackScripts.Call) (w : Expect) :
    Statement.observe c w ∉ ss := by
  rw [admitted] at ok
  simp only [search,Bool.and_eq_true] at ok
  intro present
  have closed := allowed_at ok.1.1.1 present
  cases closed

theorem callbacks_exclude_builtins {ss : List Statement} (ok : admitted ss = true)
    (ordinary : ss.any Statement.lookup = false) (id : String) (key : Objects.Key) (b : Intrinsic) :
    Statement.expose id key b ∉ ss := by
  rw [admitted] at ok
  simp only [ordinary,Bool.and_eq_true] at ok
  intro present
  have closed := allowed_at ok.1.1.1 present
  cases closed

end JsProof.Test262.SetterScripts
