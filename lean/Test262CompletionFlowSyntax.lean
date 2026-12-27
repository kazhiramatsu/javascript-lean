import Test262CompletionsSequence

/-!
Closed statement syntax. The reader permits only numeric loop
counters safely within the exact Number range. Negative or unchecked
counter states stop recognition. A failed operation is not a JS throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
inductive Condition where
  | literal (v : Scalar)
  | variable (name : String)
  | lessThan (name : String) (bound : Nat)
  | subtractOne (name : String)

inductive Mutation where
  | none
  | assign (name : String) (value : Scalar)
  | increment (name : String)

inductive Collection where
  | nullish (value : Scalar)
  | object (keys : List String)
  | array (items : List Scalar)

def Collection.enumerate : Collection → List Scalar
  | .nullish _ => []
  | .object keys => keys.map (fun k => .text (GeneratorMeta.ascii k))
  | .array xs => xs

def Collection.closable : Collection → Bool
  | .array _ => true
  | _ => false

inductive Statement where
  | blank
  | value (v : Scalar)
  | jump (kind : Exit)
  | raise (v : Scalar)
  | block (items : List Statement)
  | choose (test : Condition) (yes no : Statement)
  | label (name : String) (body : Statement)
  | once (labels : List String) (body : Statement)
  | loop (setup : Mutation) (test : Condition) (update : Mutation) (body : Statement)
  | each (name : String) (feed : Collection) (body : Statement)
  | switchOn (input : Scalar) (cases : List (Option Scalar × Statement))
  | attempt (body : Statement) (handler final : Option Statement)
  | withEmpty (body : Statement)

structure Script where
  names : List String
  setup : Mutation
  body : Statement

def number (s : State) (x : String) : Option Nat := do
  let .num n ← s.read x | none
  return n

def Condition.run (c : Condition) (s : State) : Option (Bool × State) := do
  match c with
  | .literal v => pure (v.test,s)
  | .variable x => pure ((← s.read x).test,s)
  | .lessThan x bound => pure (decide ((← number s x) < bound),s)
  | .subtractOne x =>
    let n+1 ← number s x | none
    pure (decide (n ≠ 0),← s.write x (.num n))

def Mutation.run (m : Mutation) (s : State) : Option State := do
  match m with
  | .none => pure s
  | .assign x v => s.write x v
  | .increment x =>
    let n ← number s x
    guard (n ≤ 2000)
    s.write x (.num (n+1))

def prepare (s : State) : List String → Option State
  | [] => some s
  | x :: xs => do prepare (← s.reserve x false) xs

theorem decrement {s : State} {x n} (before : number s x = some (n+1)) :
    ∃ t, (Condition.subtractOne x).run s = some (decide (n ≠ 0),t) ∧
      t.read x = some (.num n) ∧ t.log = s.log ++ [.write x (.data (.num n))] := by
  have has : (lookup x s.env).isSome = true := by
    unfold number State.read at before
    cases bind : lookup x s.env with
    | none => rw [bind] at before; cases before
    | some _ => rfl
  have written : s.write x (.num n) = some (s.install x (.data (.num n))) := by
    rw [State.write,has]
    rfl
  refine ⟨_,?_,write_read written⟩
  rw [Condition.run]
  rw [before]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [written]
  rfl

end JsProof.Test262.Completions.Flow
