import Init

/-!
A pure unary function over mathematical BigInts. There is a single recursive
binding, and the sole argument is the environment. Calls evaluate the
argument before entering the body. This model has no memory or call stack
limit. It does not model a particular engine's stack overflow exception.
-/

set_option backward.match.sparseCases false

namespace JsProof.Descent

inductive Op where
  | add | sub | mul
  deriving Repr

def Op.apply : Op → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

inductive Binary where
  | arithmetic (op : Op)
  | strictEqual
  deriving Repr

inductive Expr where
  | argument
  | literal (n : Int)
  | binary (op : Binary) (left right : Expr)
  | condition (test yes no : Expr)
  | recursive (arg : Expr)
  deriving Repr

inductive Value where
  | big (n : Int)
  | flag (b : Bool)
  deriving Repr

inductive Frame where
  | left (op : Binary) (right : Expr) (env : Int)
  | right (op : Binary) (left : Value)
  | branch (yes no : Expr) (env : Int)
  | call
  deriving Repr

abbrev Stack := List Frame

inductive State where
  | eval (env : Int) (e : Expr) (stack : Stack)
  | resume (value : Value) (stack : Stack)
  deriving Repr

def start (body : Expr) (input : Int) := State.eval input body []

/-- For two BigInts, the arithmetic operators have their exact integer
    results and strict equality tests equality of their integer values. -/
inductive Arithmetic : Binary → Value → Value → Value → Prop where
  | add : Arithmetic (.arithmetic .add) (.big a) (.big b) (.big (a + b))
  | sub : Arithmetic (.arithmetic .sub) (.big a) (.big b) (.big (a - b))
  | mul : Arithmetic (.arithmetic .mul) (.big a) (.big b) (.big (a * b))
  | same : Arithmetic .strictEqual (.big a) (.big a) (.flag true)
  | different : a ≠ b → Arithmetic .strictEqual (.big a) (.big b) (.flag false)

def calculate : Binary → Value → Value → Option Value
  | .arithmetic op, .big a, .big b => some (.big (op.apply a b))
  | .strictEqual, .big a, .big b => some (.flag (decide (a = b)))
  | _, _, _ => none

theorem calculate_iff {op a b v} : Arithmetic op a b v ↔ calculate op a b = some v := by
  constructor
  · intro h
    cases h with
    | same => simp only [calculate, decide_true]
    | different ne => simp only [calculate, decide_eq_false ne]
    | _ => rfl
  · intro h
    cases op with
    | arithmetic op =>
      cases a <;> cases b <;> cases h
      cases op
      · exact .add
      · exact .sub
      · exact .mul
    | strictEqual =>
      cases a <;> cases b <;> cases h
      rename_i a b
      by_cases eq : a = b
      · subst b
        rw [decide_eq_true rfl]
        exact .same
      · rw [decide_eq_false eq]
        exact .different eq

theorem Arithmetic.result (op : Op) (a b : Int) :
    Arithmetic (.arithmetic op) (.big a) (.big b) (.big (op.apply a b)) :=
  calculate_iff.mpr rfl

/-- Individual transitions are independent of fuel, recursion bounds and
    postconditions. A conditional here requires a Boolean comparison. -/
inductive Step (body : Expr) : State → State → Prop where
  | argument : Step body (.eval n .argument k) (.resume (.big n) k)
  | literal : Step body (.eval n (.literal x) k) (.resume (.big x) k)
  | binary : Step body (.eval n (.binary op a b) k) (.eval n a (.left op b n :: k))
  | condition : Step body (.eval n (.condition c t f) k) (.eval n c (.branch t f n :: k))
  | recursive : Step body (.eval n (.recursive e) k) (.eval n e (.call :: k))
  | right : Step body (.resume a (.left op b n :: k)) (.eval n b (.right op a :: k))
  | apply : Arithmetic op a b v →
      Step body (.resume b (.right op a :: k)) (.resume v k)
  | yes : Step body (.resume (.flag true) (.branch t f n :: k)) (.eval n t k)
  | no : Step body (.resume (.flag false) (.branch t f n :: k)) (.eval n f k)
  | enter : Step body (.resume (.big n) (.call :: k)) (.eval n body k)

def tick (body : Expr) : State → Option State
  | .eval n .argument k => some (.resume (.big n) k)
  | .eval _ (.literal x) k => some (.resume (.big x) k)
  | .eval n (.binary op a b) k => some (.eval n a (.left op b n :: k))
  | .eval n (.condition c t f) k => some (.eval n c (.branch t f n :: k))
  | .eval n (.recursive e) k => some (.eval n e (.call :: k))
  | .resume v (.left op b n :: k) => some (.eval n b (.right op v :: k))
  | .resume w (.right op v :: k) => (calculate op v w).map fun u => .resume u k
  | .resume (.flag b) (.branch t f n :: k) => some (.eval n (if b then t else f) k)
  | .resume (.big n) (.call :: k) => some (.eval n body k)
  | .resume _ _ => none

inductive Steps (body : Expr) : Nat → State → State → Prop where
  | refl : Steps body 0 x x
  | next : Step body x y → Steps body n y z → Steps body (n + 1) x z

variable {body : Expr} {x y z : State} {m n fuel : Nat} {v w : Value}

theorem tick_iff : Step body x y ↔ tick body x = some y := by
  constructor
  · intro h
    cases h with
    | apply arith => rw [tick, calculate_iff.mp arith]; rfl
    | _ => rfl
  · intro h
    cases x with
    | eval env e k =>
      cases e <;> cases h
      · exact .argument
      · exact .literal
      · exact .binary
      · exact .condition
      · exact .recursive
    | resume value stack =>
      cases stack with
      | nil => cases value <;> cases h
      | cons frame k =>
        cases frame with
        | left => cases h; exact .right
        | right op a =>
          rw [tick] at h
          cases eq : calculate op a value with
          | none => rw [eq] at h; cases h
          | some r => rw [eq] at h; cases h; exact .apply (calculate_iff.mpr eq)
        | branch t f env =>
          cases value with
          | big => cases h
          | flag b =>
            cases b <;> cases h
            · exact .no
            · exact .yes
        | call => cases value <;> cases h; exact .enter

theorem deterministic (a : Step body x y) (b : Step body x z) : y = z :=
  Option.some.inj ((tick_iff.mp a).symm.trans (tick_iff.mp b))

theorem Steps.chain (a : Steps body n x y) (b : Steps body m y z) :
    Steps body (n + m) x z := by
  induction a with
  | refl => rw [Nat.zero_add]; exact b
  | next h _ ih => rw [Nat.succ_add]; exact .next h (ih b)

theorem Steps.prefix (h : Steps body n x y) (le : m ≤ n) :
    ∃ z, Steps body m x z := by
  induction h generalizing m with
  | refl => cases Nat.eq_zero_of_le_zero le; exact ⟨_, .refl⟩
  | next first _ ih =>
    cases m with
    | zero => exact ⟨_, .refl⟩
    | succ m =>
      obtain ⟨z, rest⟩ := ih (Nat.le_of_succ_le_succ le)
      exact ⟨z, .next first rest⟩

/-- An exhausted run can be continued. A stuck run represents ill-typed
    internal syntax. Neither outcome is a source-language exception. -/
inductive Attempt where
  | done (value : Value)
  | exhausted
  | stuck
  deriving Repr

def stop : State → Attempt → Attempt
  | .resume v [], _ => .done v
  | _, fallback => fallback

def run (body : Expr) : Nat → State → Attempt
  | 0, s => stop s .exhausted
  | fuel+1, s => match tick body s with
    | some t => run body fuel t
    | none => stop s .stuck

theorem run_final (body : Expr) (fuel : Nat) (v : Value) :
    run body fuel (.resume v []) = .done v := by cases fuel <;> cases v <;> rfl

theorem Steps.shift (h : Steps body n x y) (fuel : Nat) :
    run body (n + fuel) x = run body fuel y := by
  induction h with
  | refl => rw [Nat.zero_add]
  | next first _ ih =>
    rw [Nat.succ_add, run, tick_iff.mp first]
    exact ih

theorem Steps.enough (h : Steps body n x (.resume v [])) (le : n ≤ fuel) :
    run body fuel x = .done v := by
  obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le le
  rw [eq, h.shift, run_final]

theorem Steps.insufficient (h : Steps body n x y) (lt : fuel < n) :
    run body fuel x = .exhausted := by
  induction h generalizing fuel with
  | refl => exact False.elim (Nat.not_lt_zero _ lt)
  | next first _ ih =>
    cases fuel with
    | zero => cases first <;> rfl
    | succ fuel =>
      rw [run, tick_iff.mp first]
      exact ih (Nat.lt_of_succ_lt_succ lt)

theorem Steps.budget (h : Steps body n x (.resume v [])) (fuel : Nat) :
    run body fuel x = if n ≤ fuel then .done v else .exhausted := by
  split
  · exact h.enough (by assumption)
  · exact h.insufficient (Nat.lt_of_not_ge (by assumption))

private theorem stop_done {fallback : Attempt} (hn : ∀ v, fallback ≠ .done v)
    (h : stop x fallback = .done v) : x = .resume v [] := by
  cases x with
  | eval => exact False.elim (hn _ h)
  | resume a k =>
    cases k with
    | nil => cases h; rfl
    | cons => exact False.elim (hn _ h)

theorem run_done_iff : run body fuel x = .done v ↔
    ∃ n, n ≤ fuel ∧ Steps body n x (.resume v []) := by
  constructor
  · intro h
    induction fuel generalizing x with
    | zero =>
      have final := stop_done (x := x) (fallback := .exhausted) (fun _ bad => by cases bad) h
      subst x
      exact ⟨0, Nat.le_refl _, .refl⟩
    | succ fuel ih =>
      rw [run] at h
      cases eq : tick body x with
      | none =>
        rw [eq] at h
        have final := stop_done (x := x) (fallback := .stuck) (fun _ bad => by cases bad) h
        subst x
        exact ⟨0, Nat.zero_le _, .refl⟩
      | some y =>
        rw [eq] at h
        obtain ⟨n, le, rest⟩ := ih h
        exact ⟨n+1, Nat.succ_le_succ le, .next (tick_iff.mpr eq) rest⟩
  · rintro ⟨_, le, h⟩
    exact h.enough le

theorem Steps.unique (a : Steps body n x (.resume v [])) (b : Steps body m x (.resume w [])) :
    n = m ∧ v = w := by
  have le : n ≤ m := Nat.le_of_not_lt fun lt => by
    have bad := a.insufficient lt
    rw [b.enough (Nat.le_refl _)] at bad
    cases bad
  have ge : m ≤ n := Nat.le_of_not_lt fun lt => by
    have bad := b.insufficient lt
    rw [a.enough (Nat.le_refl _)] at bad
    cases bad
  exact ⟨Nat.le_antisymm le ge, Attempt.done.inj
    ((a.enough le).symm.trans (b.enough (Nat.le_refl _)))⟩

/-- Every finite length is realized by a path of actual transitions. In
    this deterministic machine these are compatible prefixes. -/
def Diverges (body : Expr) (x : State) : Prop := ∀ n, ∃ y, Steps body n x y

theorem Diverges.exhausted (h : Diverges body x) (fuel : Nat) :
    run body fuel x = .exhausted := by
  obtain ⟨_, longer⟩ := h (fuel+1)
  exact longer.insufficient (Nat.lt_succ_self _)

theorem Diverges.no_result (h : Diverges body x) (v : Value) (n : Nat) :
    ¬ Steps body n x (.resume v []) := by
  intro finished
  have bad := h.exhausted n
  rw [finished.enough (Nat.le_refl _)] at bad
  cases bad

/-- Exact cost from the already entered unary function body. -/
def Exec (body : Expr) (input result : Int) (cost : Nat) : Prop :=
  Steps body cost (start body input) (.resume (.big result) [])

end JsProof.Descent
