import Test262EvalBuiltinRealm

/-!
EvaluateNew rejects the built-in before invoking any constructor callback. The resulting native TypeError instance points at TypeError.prototype. Direct eval of a reference to an absent private binding fails before object access. The opposite lexical scope only reaches the next check, with no claim that a private slot exists.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalBuiltin
open JsProof.Values JsProof.Objects
open GeneratorMeta (V Store World Role fn key num str)

open CallSequence (Constructors)
open GeneratorMeta (ascii)

def construct (build : Heap Unit → ObjectId → List V → ObjectId → Option (Outcome Unit ObjectId)) :=
  CallSequence.construct (S:=Unit)
    ⟨fun h i => ((world h).role i).constructible,build⟩ initial
    (fun h => some (.normal (.object evalId),h)) []

def caught := initial.allocate {prototype := some 4}

theorem not_constructor (build) :
    ((world initial).role evalId).callable = true ∧
    ((world initial).role evalId).constructible = false ∧
    construct build = some (.typeError,initial) ∧
    initial.node caught.1 = none ∧
    (world caught.2).instanceTest (.object caught.1) 3 = some true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

inductive Resolution where
  | continueWithAccess
  | syntaxError
  deriving Repr, Lean.ToExpr

def privateName := ascii "f"

def present (name : Values.Text) : List Values.Text → Bool
  | [] => false
  | x::xs => if name = x then true else present name xs

theorem present_iff : present n xs = true ↔ n ∈ xs := by
  induction xs with
  | nil => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | cons a as ih =>
    rw [present,List.mem_cons]
    by_cases yes : n = a
    · rw [ite_eq_left yes]
      exact ⟨fun _ => .inl yes,fun _ => rfl⟩
    · rw [ite_eq_right yes,ih]
      exact ⟨.inr,fun m => m.resolve_left yes⟩

def privateEval (src : Text) (scope : List Text) (h : Store) : Option (Resolution × Store) :=
  if src = ascii "o.#f" then
    some (if present privateName scope then .continueWithAccess else .syntaxError,h)
  else none

theorem private_iff :
    privateEval src scope h = some (.syntaxError,t) ↔
    src = ascii "o.#f" ∧ privateName ∉ scope ∧ t = h := by
  unfold privateEval
  split
  · next same =>
    cases seen : present privateName scope with
    | false =>
      have no : privateName ∉ scope := by
        intro m
        cases seen.symm.trans (present_iff.mpr m)
      exact ⟨fun eq => ⟨same,no,by cases eq;rfl⟩,fun ok => by rw [ok.2.2];rfl⟩
    | true =>
      exact ⟨fun bad => (by cases bad),fun ok => False.elim (ok.2.1 (present_iff.mp seen))⟩
  · next away => exact ⟨fun bad => (by cases bad),fun ok => False.elim (away ok.1)⟩

def localObject := initial.allocate {prototype := some 0}

def SyntaxError (src : Text) :=
  initial.node localObject.1 = none ∧ localObject.2.node localObject.1 = some {prototype := some 0} ∧
  privateEval src [] localObject.2 = some (.syntaxError,localObject.2) ∧
  privateEval src [privateName] localObject.2 = some (.continueWithAccess,localObject.2)

theorem syntax_iff : SyntaxError src ↔ src = ascii "o.#f" := by
  constructor
  · intro ok
    exact (private_iff.mp ok.2.2.1).1
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.EvalBuiltin
