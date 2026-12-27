import Test262SpreadOrder

/-! Evaluation of spread positions. An unresolved reference fails before
iterator acquisition, including the special object-literal form. No
callback runs after failure. Successful apply uses the dense elements
produced by the ArrayAccumulation steps in the same order. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpreadScripts
open Spread

inductive Action where
  | atom (n : Nat)
  | missing
  | iterate (seq : Sequence) (assigned : Bool)
  deriving Repr

def classify (env : Setup) : Slot → Option Action
  | .atom n => some (.atom n)
  | .missingObject _ | .spread .missing => some .missing
  | .spread .generator => some (.iterate .generator false)
  | .spread (.literal xs) => some (.iterate (.array xs) false)
  | .spread .iter => match env with
    | .custom mode => some (.iterate (.custom mode) false)
    | _ => none
  | .spread (.source assign) => match env with
    | .source xs => some (.iterate (.array xs) assign)
    | _ => none

structure State where
  items : List Nat := []
  alias : Bool := false
  runs : List Run := []
  failure : Option Failure := none
  deriving Repr, DecidableEq

def State.add (s : State) (n : Nat) : State := {s with items := s.items ++ [n]}

def State.unbound (s : State) : State := {s with failure := some .reference}

def State.accept (s : State) (assign : Bool) (r : Run) : State :=
  {items := s.items ++ r.items, alias := s.alias || assign, runs := r :: s.runs,
   failure := match r.exit with | .exhausted => none | .abrupt _ e => some e}

def Action.eval (s : State) : Action → Option State
  | .atom n => some (s.add n)
  | .missing => some s.unbound
  | .iterate seq assign => seq.run.map (s.accept assign)

def execute (env : Setup) (s : State) : List Slot → Option State
  | [] => some s
  | slot :: tail =>
    match s.failure with
    | some _ => some s
    | none => do
      let a ← classify env slot
      let t ← a.eval s
      execute env t tail

-- For the admitted dense integer lists, ArrayAccumulation, apply's
-- CreateListFromArrayLike and the non-mapped argument positions of an
-- empty-parameter function all preserve these indexed primitive values.
def copyElements : List Nat → List Nat
  | [] => []
  | x :: xs => x :: copyElements xs

def delivered (form : Form) (s : State) : Option (List Nat) :=
  match s.failure,form with
  | some _,_ | _,.array => none
  | none,.apply => some (copyElements s.items)
  | none,.call | none,.construct => some s.items

def atIndex : List Nat → Nat → Option Nat
  | [], _ => none
  | n :: _, 0 => some n
  | _ :: tail, i+1 => atIndex tail i

def Test.observe (s : State) (args : List Nat) : Test → Bool
  | .length n => decide (args.length = n)
  | .index i n => decide (atIndex args i = some n)
  | .alias => s.alias

def Goal.check (form : Form) (s : State) : Goal → Bool
  | .raises e => decide (s.failure = some e)
  | .returns body bump count =>
    match delivered form s with
    | none => false
    | some args => body.all (Test.observe s args) && decide (0+bump = count)

def Statement.check (stmt : Statement) : Bool :=
  match execute stmt.setup {} stmt.slots with
  | none => false
  | some s => decide (s.items.length ≤ 4294967295) && stmt.goal.check stmt.form s

def check : List Statement → Bool
  | [stmt] => stmt.check
  | _ => false

end JsProof.Test262.SpreadScripts
