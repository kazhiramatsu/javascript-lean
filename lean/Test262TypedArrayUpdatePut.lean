import Test262TypedArrayUpdateMatch

/-! A checked right operand is primitive, symbolic or a closed
valueOf that throws a Test262Error. Its fresh error identity cannot
escape a successful assertion. The same projection can therefore
be reused for successive invocations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdate
open Objects
open TypedArrayWrite (Layout State Converted Mutation ElementWrite)
open Values (Number Datum)

def failure : ObjectId := 1

def abrupt : TypedArrayWrite.Primitive S := fun id s =>
  if id = 0 then some (.throwValue (.object failure),s) else none

def cast (a : Image) : Objects.Value → Option (Objects.Completion Datum)
  | .primitive d => TypedArrayWrite.scalar a.big d
  | .symbol _ => some .typeError
  | .object id => if id = 0 then some (.throwValue (.object failure)) else none

abbrev Verdict := Objects.Completion Bool

def put (a : Image) (n : Number) (v : Objects.Value) : Option (Verdict × Image) := do
  match ← cast a v with
  | .normal d =>
    match a.index n with
    | none => return (.normal true,a)
    | some i =>
      if a.supports d then return (.normal true,a.update i d) else none
  | .typeError => return (.typeError,a)
  | .throwValue x => return (.throwValue x,a)

variable {S : Type} {a b : Image} {c : Layout} {s : State S} {n : Number}
  {v : Objects.Value} {answer : Verdict}

theorem Mirrors.cast (initial : Mirrors a c s) (got : cast a v = some result) :
    Converted abrupt c s v (result,s) := by
  cases v with
  | primitive d =>
    rw [cast,initial.agrees] at got
    exact .scalar rfl got
  | symbol => cases got;exact .typeError rfl
  | object id =>
    rw [cast] at got
    by_cases zero : id = 0
    · subst id;cases got;exact .thrown rfl
    · rw [ite_eq_right zero] at got;cases got

theorem Mirrors.put (initial : Mirrors a c s)
    (ok : put a n v = some (answer,b)) :
    ∃ t, ElementWrite abrupt c s n v (answer,t) ∧ Mirrors b c t := by
  obtain ⟨result,cast,step⟩ := Assign.bind_some_iff.mp ok
  have actual := initial.cast cast
  cases result with
  | typeError => cases step;exact ⟨s,.typeError actual,initial⟩
  | throwValue x => cases step;exact ⟨s,.thrown actual,initial⟩
  | normal d =>
    cases found : a.index n with
    | none =>
      rw [found] at step;cases step
      exact ⟨s,.done actual (.invalid (initial.missing found)),initial⟩
    | some i =>
      rw [found] at step
      have valid := initial.valid.mp found
      cases fits : a.supports d with
      | false => dsimp only at step;rw [fits] at step;cases step
      | true =>
        dsimp only at step;rw [ite_eq_left fits] at step;cases step
        obtain ⟨word,nan,encoded,_⟩ := initial.encoded fits
        have effect : Mutation c s n d (TypedArrayWrite.write c s i word) := .hit valid encoded
        exact ⟨_,.done actual effect,initial.updated valid fits effect⟩

end JsProof.Test262.TypedArrayUpdate
