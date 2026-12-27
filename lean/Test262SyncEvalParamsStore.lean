import Test262SyncEvalParamsFrame

/-!
An arguments-only projection. A direct eval in a parameter initializer can create a binding in the callee variable record. The closure stores a chain of region identifiers, so calling it reads the current store. The body then gets distinct variable and lexical records. Unresolved references leave the fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
inductive Cell where
  | pending | undefined | unmapped | function
  | text (value : Text)
  deriving Repr, DecidableEq

def Cell.from : AsyncEvalParams.Slot → Cell
  | .uninitialized => .pending
  | .undefined => .undefined
  | .unmappedArguments => .unmapped

def Cell.initialize : Option Text → Cell
  | none => .undefined
  | some v => .text v

inductive Region where
  | lexical | variables | parameters | caller
  deriving Repr, DecidableEq

abbrev Chain := List Region
def argumentsChain : Chain := [.parameters,.caller]
def bodyChain : Chain := [.lexical,.variables] ++ argumentsChain

structure Store where
  global : Global
  caller : Option Cell := none
  parameters : Option Cell := none
  variables : Option Cell := none
  lexical : Option Cell := none
  saved : Option Chain := none
  deriving Repr

def Target.start (t : Target) (old : Global) : Store :=
  {global := old, parameters := (AsyncEvalParams.lookup "arguments" t.frame).map Cell.from}

def Store.allocate (s : Store) (d : AsyncEvalParams.Inner.Declaration) :=
  if d.name == .arguments then {s with caller := some (Cell.initialize d.initial)} else s

def Store.capture (s : Store) (t : Target) :=
  match t with
  | .arrow a => if a.captures then {s with saved := some argumentsChain} else s
  | .ordinary _ => s

def Store.enter (s : Store) : Binding → Store
  | .absent => s
  | .function => {s with variables := some .function}
  | .variable v => {s with variables := some (.text v)}
  | .lexical v => {s with lexical := some (.text v)}

def Store.slot (s : Store) : Region → Option Cell
  | .lexical => s.lexical
  | .variables => s.variables
  | .parameters => s.parameters
  | .caller => s.caller

def Store.read (s : Store) : Chain → Option Cell
  | [] => none
  | r :: rs => match s.slot r with
    | some v => some v
    | none => s.read rs

def Store.invoke (s : Store) : Option Cell :=
  s.saved.bind s.read

inductive Found (s : Store) : Chain → Cell → Prop where
  | here : s.slot r = some v → Found s (r::rs) v
  | parent : s.slot r = none → Found s rs v → Found s (r::rs) v

theorem found_iff {s : Store} {chain : Chain} {v : Cell} :
    s.read chain = some v ↔ Found s chain v := by
  induction chain with
  | nil => constructor <;> intro h <;> cases h
  | cons r rs ih =>
    rw [Store.read]
    cases h : s.slot r with
    | none =>
      constructor
      · exact fun eq => .parent h (ih.mp eq)
      · intro proof
        cases proof with
        | here hit => rw [h] at hit; cases hit
        | parent _ p => exact ih.mpr p
    | some val =>
      constructor
      · intro eq
        change some val = some v at eq
        cases eq
        exact .here h
      · intro proof
        cases proof with
        | here hit => rw [h] at hit; exact hit
        | parent empty _ => rw [h] at empty; cases empty

end JsProof.Test262.SyncEvalParams
