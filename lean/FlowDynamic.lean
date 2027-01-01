import FlowSteps

/-!
The type of a variable need not be known at a call site. A guard
classifies the actual value after evaluating its expression, including
any effects and the exact function registry. The argument list may be
empty, or contain ignored extra values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

inductive TypeTag where
  | undefined | object | boolean | number | bigint | string | symbol | function
  deriving DecidableEq, Repr

def TypeTag.literal : TypeTag → Val
  | .undefined => text ((bytes "undefined").map Char.toNat)
  | .object => text ((bytes "object").map Char.toNat)
  | .boolean => text ((bytes "boolean").map Char.toNat)
  | .number => text ((bytes "number").map Char.toNat)
  | .bigint => text ((bytes "bigint").map Char.toNat)
  | .string => text ((bytes "string").map Char.toNat)
  | .symbol => text ((bytes "symbol").map Char.toNat)
  | .function => text ((bytes "function").map Char.toNat)

def classify (m : Module) (h : Heap) : Val → TypeTag
  | .primitive .undef => .undefined
  | .primitive .null => .object
  | .primitive (.flag _) => .boolean
  | .primitive (.number _) => .number
  | .primitive (.big _) => .bigint
  | .primitive (.text _) => .string
  | .symbol _ => .symbol
  | .object i => if (Module.callableIn m h i).isSome then .function else .object

theorem TypeTag.compare (a b : TypeTag) :
    strictEqual a.literal b.literal = decide (a = b) := by
  cases a <;> cases b <;> rfl

theorem classify_code (m : Module) (h : Heap) (x : Val) :
    Module.typeOf m h x = (classify m h x).literal := by
  cases x with
  | primitive d => cases d <;> rfl
  | symbol _ => rfl
  | object i =>
    unfold Module.typeOf
    rw [Module.typeName,classify]
    split <;> rfl

theorem classify_bigint (m : Module) (h : Heap) (x : Val) :
    classify m h x = .bigint ↔ ∃ z, x = big z := by
  constructor
  · cases x with
    | primitive d =>
      cases d with
      | big z => exact fun _ => ⟨z,rfl⟩
      | _ => intro h; cases h
    | symbol _ => intro h; cases h
    | object _ => rw [classify]; split <;> intro h <;> cases h
  · rintro ⟨_,rfl⟩
    rfl

theorem classify_function (m : Module) (h : Heap) (x : Val) :
    classify m h x = .function ↔ ∃ i fn, x = .object i ∧ Module.callableIn m h i = some fn := by
  cases x with
  | primitive d => cases d <;> exact ⟨nofun,fun ⟨_,_,eq,_⟩ => by cases eq⟩
  | symbol _ => exact ⟨nofun,fun ⟨_,_,eq,_⟩ => by cases eq⟩
  | object i =>
    rw [classify]
    cases found : Module.callableIn m h i with
    | none =>
      refine ⟨nofun,?_⟩
      rintro ⟨_,_,eq,someFn⟩; cases eq; rw [found] at someFn; cases someFn
    | some fn => exact ⟨fun _ => ⟨i,fn,rfl,found⟩,fun _ => rfl⟩

theorem classify_object (m : Module) (h : Heap) (x : Val) :
    classify m h x = .object ↔ x = .primitive .null ∨
      ∃ i, x = .object i ∧ Module.callableIn m h i = none := by
  cases x with
  | primitive d =>
    cases d with
    | null => exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
    | _ =>
      refine ⟨nofun,?_⟩
      rintro (eq | ⟨_,eq,_⟩) <;> cases eq
  | symbol _ =>
    refine ⟨nofun,?_⟩
    rintro (eq | ⟨_,eq,_⟩) <;> cases eq
  | object i =>
    rw [classify]
    cases found : Module.callableIn m h i with
    | none => exact ⟨fun _ => .inr ⟨i,rfl,found⟩,fun _ => rfl⟩
    | some fn =>
      refine ⟨nofun,?_⟩
      rintro (eq | ⟨_,eq,gap⟩)
      · cases eq
      · cases eq; rw [found] at gap; cases gap

variable {sys : Machine} {m : Module} {s t u : World} {v x : Val}
  {e yes no : Expr} {k : TypeTag}

theorem Runs.typeOf (step : Runs sys (eval m e) s (.ok v) t) :
    Runs sys (eval m (.typeOf e)) s (.ok (Module.typeOf m t.heap v)) t := by
  apply Runs.value
  rw [evaluate]
  exact step.thenDo (.read .done)

theorem Runs.typeIs (step : Runs sys (eval m e) s (.ok v) t) (tag : TypeTag) :
    Runs sys (eval m (.binary .eq (.typeOf e) (.lit tag.literal))) s
      (.ok (flag (decide (classify m t.heap v = tag)))) t := by
  refine Runs.binary (x := Module.typeOf m t.heap v) (y := tag.literal)
    step.typeOf rfl .done ?_
  change some (Except.ok (ε := Abrupt) (flag (strictEqual _ _))) = _
  rw [classify_code,TypeTag.compare]

theorem Runs.typeIsNot (step : Runs sys (eval m e) s (.ok v) t) (tag : TypeTag) :
    Runs sys (eval m (.binary .ne (.typeOf e) (.lit tag.literal))) s
      (.ok (flag (!decide (classify m t.heap v = tag)))) t := by
  refine Runs.binary (x := Module.typeOf m t.heap v) (y := tag.literal)
    step.typeOf rfl .done ?_
  change some (Except.ok (ε := Abrupt) (flag (!strictEqual _ _))) = _
  rw [classify_code,TypeTag.compare]

theorem Runs.choose (step : Runs sys (eval m e) s (.ok v) u)
    (body : Runs sys (eval m (if truth v then yes else no)) u (.ok x) t) :
    Runs sys (eval m (.choose e yes no)) s (.ok x) t := by
  apply Runs.value
  rw [evaluate]
  apply step.thenDo
  apply Runs.rvalue
  split <;> rename_i h
  · rw [ite_eq_left h] at body; exact body
  · rw [ite_eq_right h] at body; exact body

/-- The selected proof may use the type fact. Neither branch is run
twice and both start in the post-state of the tested expression. -/
theorem Runs.narrow (step : Runs sys (eval m e) s (.ok v) u)
    (hit : classify m u.heap v = k → Runs sys (eval m yes) u (.ok x) t)
    (miss : classify m u.heap v ≠ k → Runs sys (eval m no) u (.ok x) t) :
    Runs sys (eval m (.choose (.binary .eq (.typeOf e) (.lit k.literal)) yes no))
      s (.ok x) t := by
  apply Runs.choose (step.typeIs k)
  by_cases h : classify m u.heap v = k
  · rw [decide_eq_true h]; exact hit h
  · rw [decide_eq_false h]; exact miss h

def firstArgument : List Val → Val
  | [] => .undef
  | x :: _ => x

def totalUnary (name : String) (result : Val → Reply) : Contract where
  name := name
  pre := fun _ _ _ => True
  post := fun h _ args out t => t = h ∧ out = result (firstArgument args)

theorem totalUnary_live {m : Module} {name result} : (totalUnary name result).live m :=
  Contract.witness (args := []) (fun _ h => by cases h) trivial

theorem totalUnary_body {cs : Contracts} {fn : Decl} {p name : String} {result : Val → Reply}
    (params : fn.params = [p])
    (run : ∀ h r x, wp (guarded m cs) (Act.finishCall (execList m fn.body))
      (fun o t => t.heap = h ∧ o = result x) ⟨h,[Env.params [p] [x]],r⟩) :
    Body m cs fn (totalUnary name result) := by
  intro h r args _
  rw [params]
  cases args with
  | nil => exact run h r .undef
  | cons x xs => exact run h r x

end JsProof.Flow
