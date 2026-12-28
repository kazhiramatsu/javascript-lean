import ObjectCallbackFrames

/-! ECMA-262 (2025) §§20.2.3.1 and 20.2.3.3.
The arguments below have already been evaluated, including thisArg.
A list provider implements CreateListFromArrayLike. If the receiver is
not callable, no array-like access occurs. The target receives the
original thisArg. Its own [[Call]] determines whether to coerce it. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.FunctionDispatch

inductive Request where
  | call (actuals : List Value)
  | apply (argArray : Value)
  deriving Repr, Lean.ToExpr

abbrev ListFrom (S : Type) := Heap S → ObjectId → Option (Outcome S (List Value))
abbrev Invoke (S : Type) := Heap S → ObjectId → Value → List Value → Option (Outcome S Value)

variable {S : Type}

def collect (read : ListFrom S) (h : Heap S) : Request → Option (Outcome S (List Value))
  | .call vs => some (.normal vs,h)
  | .apply (.primitive .undef) | .apply (.primitive .null) => some (.normal [],h)
  | .apply (.object id) => read h id
  | .apply _ => some (.typeError,h)

def forward (read : ListFrom S) (call : Invoke S) (h : Heap S) (i : ObjectId)
    (arg : Value) (q : Request) : Option (Outcome S Value) := do
  let result ← collect read h q
  result.bind fun vs s => call s i arg vs

def run (enabled : Heap S → ObjectId → Bool) (read : ListFrom S) (call : Invoke S)
    (h : Heap S) (arg : Value) (q : Request) : Value → Option (Outcome S Value)
  | .object i =>
    if enabled h i then forward read call h i arg q else some (.typeError,h)
  | _ => some (.typeError,h)

inductive Forwarded (read : ListFrom S) (call : Invoke S) (h : Heap S) (i : ObjectId)
    (arg : Value) (q : Request) : Outcome S Value → Prop where
  | typeError : collect read h q = some (.typeError,t) →
      Forwarded read call h i arg q (.typeError,t)
  | thrown : collect read h q = some (.throwValue e,t) →
      Forwarded read call h i arg q (.throwValue e,t)
  | called : collect read h q = some (.normal vs,t) →
      call t i arg vs = some out → Forwarded read call h i arg q out

variable {read : ListFrom S} {h t : Heap S} {q : Request}
  {call : Invoke S} {enabled : Heap S → ObjectId → Bool}
  {i : ObjectId} {arg target : Value} {out : Outcome S Value}
theorem forward_iff : forward read call h i arg q = some out ↔
    Forwarded read call h i arg q out := by
  constructor
  · intro ok
    obtain ⟨⟨result,s⟩,step,rest⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal => exact .called step rest
    | typeError => cases rest; exact .typeError step
    | throwValue => cases rest; exact .thrown step
  · intro proof
    cases proof with
    | typeError hit | thrown hit => rw [forward,hit]; rfl
    | called hit invoked => rw [forward,hit]; exact invoked

theorem noncallable (no : ∀ i, target = .object i → enabled h i = false) :
    run enabled read call h arg q target = some (.typeError,h) := by
  cases target with
  | object j => rw [run,no j rfl]; rfl
  | _ => rfl

theorem callable (yes : enabled h i = true) :
    run enabled read call h arg q (.object i) = some out ↔
      Forwarded read call h i arg q out := by
  rw [run,yes,ite_eq_left rfl,forward_iff]

theorem normal_iff {v : Value} :
    run enabled read call h arg q target = some (.normal v,t) ↔
      ∃ j vs s, target = .object j ∧ enabled h j = true ∧
        collect read h q = some (.normal vs,s) ∧ call s j arg vs = some (.normal v,t) := by
  constructor
  · intro ok
    cases target with
    | object j =>
      cases active : enabled h j with
      | false => rw [run,active] at ok; cases ok
      | true =>
        cases (callable active).mp ok with
        | called step invoked => exact ⟨_,_,_,rfl,active,step,invoked⟩
    | _ => cases ok
  · rintro ⟨j,vs,s,rfl,yes,step,invoked⟩
    exact (callable yes).mpr (.called step invoked)

theorem abrupt_list {j : ObjectId} {e : Value} (yes : enabled h i = true)
    (raised : read h j = some (.throwValue e,t)) :
    run enabled read call h arg (.apply (.object j)) (.object i) = some (.throwValue e,t) :=
  (callable yes).mpr (.thrown raised)

theorem nullish (yes : enabled h i = true)
    (empty : q = .apply (.primitive .null) ∨ q = .apply .undef ∨ q = .call []) :
    run enabled read call h arg q (.object i) = call h i arg [] := by
  rw [run,yes,ite_eq_left rfl]
  rcases empty with rfl | rfl | rfl <;> rfl

end JsProof.Objects.FunctionDispatch
