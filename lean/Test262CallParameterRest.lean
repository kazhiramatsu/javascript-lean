import Test262CallParameterLayers

/-!
Use the empty call ticket to initialize the argument list iterator. The optional leading parameter can exhaust the list before collection. Collect the rest in a fresh array and request its first element. Only the array and the outer argument list each produce one done step. A direct eval traverses the empty eval lexical record and the parameter record on its way to the callee.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallParameter
open Values (Text Datum)
open ParameterScope (Store Frame Cell Closure Capture parameters variables globals Target
  Region Resolves invoked_iff Ticket Dispatch dispatched deliver)
open GeneratorMeta (unpack repack ascii)
open Defaults (lookup)

inductive Form where
  | arrow
  | expr (generator : Bool)
  | decl (generator : Bool)
  deriving Lean.ToExpr

def Form.target : Form → Target
  | .arrow => .arrow
  | .expr g => .expression g
  | .decl g => .declared (if g then "g" else "f") g

def Form.arrowFn : Form → Bool
  | .arrow => true
  | _ => false

def Form.resume (f : Form) := f.target.deferred

def Form.args (f : Form) : List String := if f.arrowFn then [] else ["arguments"]

def direct (_f : Form) : Ticket := ⟨2,.undef,[]⟩

theorem dispatched_empty (f : Form) :
    f.target.ticket none = some (direct f) ∧ Dispatch f.target none (direct f) ∧
    (direct f).input = some .undef := by
  have yes : f.target.ticket none = some (direct f) := by cases f <;> rfl
  exact ⟨yes,dispatched yes,(dispatched yes).argument⟩

namespace Rest
open Destructuring (Cursor Action step restValues unsupported)

def prior (early : Bool) : Action Cursor := do
  if early then
    let .none ← step true (.array []) | unsupported
    pure .done
  else pure (.array [])

def element (c : Cursor) : Action Unit := do
  let xs ← restValues c
  let .none ← step true (.array xs) | unsupported
  pure ()

def first (early : Bool) (s : Destructuring.State) := if early then s.push (.step true) else s
def remainder (early : Bool) : Cursor := if early then .done else .array []
def finalState (s : Destructuring.State) := (s.push (.step true)).push (.step true)

theorem first_done (early : Bool) (s : Destructuring.State) :
    (prior early).run s = some (.ok (remainder early),first early s) := by
  cases early <;> rfl

theorem rest_empty (early : Bool) (s : Destructuring.State) :
    (element (remainder early)).run (first early s) = some (.ok (),finalState s) := by
  cases early <;> rfl

def collect (f : Form) (early : Bool) (s : Destructuring.State) :
    Option (Cursor × Destructuring.State) := do
  let ticket ← f.target.ticket none
  let [] := ticket.args | none
  let (.ok c,t) ← (prior early).run s | none
  pure (c,t)

theorem collect_ok (f : Form) (early : Bool) (s : Destructuring.State) :
    collect f early s = some (remainder early,first early s) :=
  repack (dispatched_empty f).1 (repack (first_done early s) rfl)

theorem done_once (s : Destructuring.State) :
    (step true .done).run s = some (.ok none,s) ∧
    (restValues .done).run s = some (.ok [],s) := ⟨rfl,rfl⟩

end Rest

def firstName (early : Bool) := if early then "probe1" else "probeParam"
def lastName (early : Bool) := if early then "probe2" else "probeBody"
def slot (early : Bool) := if early then "__" else "_"

def names (f : Form) (early : Bool) :=
  (if early then ["_","__"] else ["_"]) ++ f.args

def interval (f : Form) (early : Bool) : ScopeEval.Interval := [[],names f early]

def evaluate (f : Form) (early : Bool) (t : Text) : Option Text := do
  let ⟨⟨x,some (.text v)⟩,.caller⟩ ← ScopeEval.perform false (interval f early) t | none
  guard (x = "x")
  pure v

theorem eval_scope {f early t v} (ok : evaluate f early t = some v) :
    ScopeEval.Performed false (interval f early) t ⟨⟨"x",some (.text v)⟩,.caller⟩ := by
  obtain ⟨⟨⟨x,init⟩,place⟩,ran,ok⟩ := unpack ok
  cases place with
  | isolated | syntaxError => cases init <;> (try rename_i x; cases x) <;> cases ok
  | caller =>
  cases init with
  | none => cases ok
  | some arg =>
  cases arg with
  | undef | null | flag | number | big => cases ok
  | text u =>
  obtain ⟨_,eq,ok⟩ := unpack ok
  cases ScopeEval.allowed eq
  cases ok
  exact ScopeEval.performed ran

theorem no_clash (f : Form) (early : Bool) :
    ScopeEval.instantiate false (interval f early) "x" = .caller := by
  cases f <;> cases early <;> rfl

end JsProof.Test262.CallParameter
