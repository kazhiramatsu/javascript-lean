import Test262RegExpFlagArgumentEntry

/-! Flag comparison resolves the actual flags accessor and its eight
properties on the result receiver. SyntaxError and TypeError are
observed independently of normal flag values. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagArgument
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open RegExpMatch (resolve Resolved Lookup resolved)
open RegExpRecompile (Machine initial runtime allocate allocated Allocated method ports
  original codes ReadsFlags readsFlags)
open Objects.RegExpRecompile (Compiled compile compiled_iff Exit)
open RegExpSetSite (Literal)
open RegExpInstantiate (dispatch Dispatched dispatched)

inductive Expected where
  | flags (v : Text)
  | typeError
  | syntaxError
  deriving Lean.ToExpr

def Expected.path : Expected → List Lookup
  | .flags _ => []
  | .typeError => RegExpRecompile.Expect.typeError.path
  | .syntaxError => RegExpRecompile.Expect.syntaxError.path

structure Statement where
  action : Action
  flags : Datum
  expect : Expected
  deriving Lean.ToExpr

abbrev Program := List Statement

def checkFlags (m : Machine) (i : ObjectId) (s : Text) :=
  match m.slots i with
  | none => false
  | some q => ports m i && decide (codes (original q) = s)

def CheckedFlags (m : Machine) (i : ObjectId) (s : Text) :=
  ∃ q, m.slots i = some q ∧ ReadsFlags m i (original q) ∧ codes (original q) = s

theorem checkedFlags (ok : checkFlags m i s = true) : CheckedFlags m i s := by
  unfold checkFlags at ok
  split at ok
  next => cases ok
  next q slot =>
    obtain ⟨path,same⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨q,slot,readsFlags _ path,of_decide_eq_true same⟩

def observe (m : Machine) : Expected → Exit → Bool
  | .flags s,.returned i => checkFlags m i s
  | .typeError,.typeError | .syntaxError,.syntaxError => true
  | _,_ => false

inductive Observed (m : Machine) : Expected → Exit → Prop
  | value : CheckedFlags m i s → Observed m (.flags s) (.returned i)
  | typeError : Observed m .typeError .typeError
  | syntaxError : Observed m .syntaxError .syntaxError

theorem observed (ok : observe m goal status = true) : Observed m goal status := by
  cases goal <;> cases status <;> first | cases ok | exact .value (checkedFlags ok)
  all_goals first | exact .typeError | exact .syntaxError

def run : Machine → Program → Option Machine
  | m,[] => some m
  | m,s :: ss => do
    if resolve m.heap s.expect.path then
      let (result,u) ← enter m s.flags s.action
      if observe u s.expect result then run u ss else none
    else none

inductive Ran : Machine → Program → Machine → Prop
  | done : Ran m [] m
  | next : Resolved m.heap s.expect.path →
    Entered m s.flags s.action (result,u) → Observed u s.expect result →
    Ran u ss t → Ran m (s :: ss) t

theorem ran (ok : run m p = some t) : Ran m p t := by
  induction p generalizing m with
  | nil => cases ok;exact .done
  | cons s ss ih =>
    rw [run] at ok
    split at ok
    next path =>
      obtain ⟨⟨result,u⟩,hit,ok⟩ := Assign.bind_some_iff.mp ok
      dsimp only at ok
      split at ok
      next good => exact .next (resolved path) (entered hit) (observed good) (ih ok)
      next => cases ok
    next => cases ok

def check (p : Program) := (run initial p).isSome
def Verified (p : Program) := ∃ t, Ran initial p t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases e : run initial p with
  | none => rw [e] at ok;cases ok
  | some t => exact ⟨t,ran e⟩

end JsProof.Test262.RegExpFlagArgument
