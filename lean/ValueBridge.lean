import Correspondence
import ValueMachine
import ValueInput

/- The common control-flow fragment of the M1 and M2 machines.
   M1 values are BigInts or Booleans. Neither is nullish. Each leaf read
   must agree with a literal or a successful M1 environment lookup. -/
set_option backward.match.sparseCases false

namespace JsProof.Values.Bridge

def observe (v : Value) : Output Value := .ret v v.truth false

variable {A : Type}

-- A relation on whole trees. Even the unchosen branches must be shared.
inductive Shared (ρ : Env) (s : Interpreter A Value) : Expr → Tree A → Prop where
  | lit : s.read a = observe v → Shared ρ s (.lit v) (.leaf a)
  | var : ρ.lookup name = some v → s.read a = observe v →
      Shared ρ s (.var name pos) (.leaf a)
  | andOp : Shared ρ s l a → Shared ρ s r b →
      Shared ρ s (.bin .andOp l r) (.bin .andOp a b)
  | orOp : Shared ρ s l a → Shared ρ s r b →
      Shared ρ s (.bin .orOp l r) (.bin .orOp a b)
  | cond : Shared ρ s c t → Shared ρ s l a → Shared ρ s r b →
      Shared ρ s (.cond c l r) (.cond t a b)

-- Every live M1 frame captures the same environment. The correspondence
-- keeps the exact pending branch and the complete tail of each stack.
inductive Stacks (ρ : Env) (s : Interpreter A Value) : Stack → List (Frame A) → Prop where
  | nil : Stacks ρ s [] []
  | andOp : Shared ρ s r b → Stacks ρ s k z →
      Stacks ρ s (.left .andOp r ρ :: k) (.logical .andOp b :: z)
  | orOp : Shared ρ s r b → Stacks ρ s k z →
      Stacks ρ s (.left .orOp r ρ :: k) (.logical .orOp b :: z)
  | branch : Shared ρ s l a → Shared ρ s r b → Stacks ρ s k z →
      Stacks ρ s (.branch l r ρ :: k) (.branch a b :: z)

inductive Related (ρ : Env) (s : Interpreter A Value) (tr : History) :
    JsProof.State → State A Value → Prop where
  | visit : Shared ρ s e a → Stacks ρ s k z →
      Related ρ s tr (.eval ρ e k tr) (.visit a z)
  | resume (v : Value) : Stacks ρ s k z →
      Related ρ s tr (.resume (.ret v) k tr) (.resume (observe v) z)

variable {ρ : Env} {s : Interpreter A Value} {tr : History} {p : Program}
  {x x' : JsProof.State} {y y' : State A Value} {e : Expr} {a : Tree A} {v : Value}

theorem Related.history (r : Related ρ s tr x y) : x.history = tr := by
  cases r <;> rfl

-- Either both machines have returned the same operand, or they perform
-- precisely one step each. No steps disappear at a short circuit.
theorem advance (r : Related ρ s tr x y) (p : Program) :
    (∃ v, x = .resume (.ret v) [] tr ∧ y = .resume (observe v) []) ∨
    (∃ x' y', JsProof.Step p x x' ∧ Step s y y' ∧ Related ρ s tr x' y') := by
  cases r with
  | visit pair stacks =>
    right
    cases pair with
    | lit read =>
      refine ⟨_, _, .lit, .leaf, ?_⟩
      rw [read]
      exact .resume _ stacks
    | var found read =>
      refine ⟨_, _, .var found, .leaf, ?_⟩
      rw [read]
      exact .resume _ stacks
    | andOp l r => exact ⟨_, _, .bin, .bin, .visit l (.andOp r stacks)⟩
    | orOp l r => exact ⟨_, _, .bin, .bin, .visit l (.orOp r stacks)⟩
    | cond c l r => exact ⟨_, _, .cond, .cond, .visit c (.branch l r stacks)⟩
  | resume v stacks =>
    cases stacks with
    | nil => exact .inl ⟨v, rfl, rfl⟩
    | andOp r tail =>
      right
      cases h : v.truth with
      | false => exact ⟨_, _, .andSkip h, .skip h, .resume v tail⟩
      | true => exact ⟨_, _, .andNext h, .take h, .visit r tail⟩
    | orOp r tail =>
      right
      cases h : v.truth with
      | false =>
        have next : (!v.truth) = true := by rw [h]; rfl
        exact ⟨_, _, .orNext h, .take next, .visit r tail⟩
      | true =>
        have skip : (!v.truth) = false := by rw [h]; rfl
        exact ⟨_, _, .orSkip h, .skip skip, .resume v tail⟩
    | branch l r tail =>
      right
      cases h : v.truth with
      | false => exact ⟨_, _, .no h, .no (congrArg some h), .visit r tail⟩
      | true => exact ⟨_, _, .yes h, .yes (congrArg some h), .visit l tail⟩

theorem step_forward (r : Related ρ s tr x y) (h : JsProof.Step p x x') :
    ∃ y', Step s y y' ∧ Related ρ s tr x' y' := by
  rcases advance r p with ⟨_, rfl, rfl⟩ | ⟨_, _, a, b, next⟩
  · cases h
  · cases JsProof.step_deterministic a h
    exact ⟨_, b, next⟩

theorem step_backward (r : Related ρ s tr x y) (h : Step s y y') (p : Program) :
    ∃ x', JsProof.Step p x x' ∧ Related ρ s tr x' y' := by
  rcases advance r p with ⟨_, rfl, rfl⟩ | ⟨_, _, a, b, next⟩
  · cases h
  · cases Values.deterministic b h
    exact ⟨_, a, next⟩

theorem path_forward (r : Related ρ s tr x y) (h : JsProof.Path p x x') :
    ∃ n y', Within s n y y' ∧ Related ρ s tr x' y' := by
  induction h generalizing y with
  | refl => exact ⟨0, _, .refl, r⟩
  | more step _ ih =>
    obtain ⟨_, next, aligned⟩ := step_forward r step
    obtain ⟨n, _, tail, done⟩ := ih aligned
    exact ⟨n+1, _, .more next tail, done⟩

theorem path_backward (r : Related ρ s tr x y) {n : Nat} (h : Within s n y y') (p : Program) :
    ∃ x', JsProof.Path p x x' ∧ Related ρ s tr x' y' := by
  induction h generalizing x with
  | refl => exact ⟨_, .refl, r⟩
  | more step _ ih =>
    obtain ⟨_, next, aligned⟩ := step_backward r step p
    obtain ⟨_, tail, done⟩ := ih aligned
    exact ⟨_, .more next tail, done⟩

theorem history_unchanged (shared : Shared ρ s e a)
    (h : JsProof.Path p (.eval ρ e [] tr) x') : x'.history = tr := by
  obtain ⟨_, _, _, alignment⟩ := path_forward (.visit shared .nil) h
  exact alignment.history

-- This distinguishes running out of fuel from getting stuck. The
-- unrepresented outcomes include M1 RangeError and M2 prototype lookup.
inductive Agreement (tr : History) : Attempt → Option (Output Value) → Prop where
  | exhausted : Agreement tr .exhausted none
  | done (v : Value) : Agreement tr (.done (.ret v) tr) (some (observe v))

theorem same_budget (r : Related ρ s tr x y) (p : Program) (n : Nat) :
    Agreement tr (JsProof.run p n x) (drive s n y) := by
  induction n generalizing x y with
  | zero =>
    cases r with
    | visit => exact .exhausted
    | resume v stacks =>
      cases stacks with
      | nil => exact .done v
      | _ => exact .exhausted
  | succ n ih =>
    rcases advance r p with ⟨v, rfl, rfl⟩ | ⟨_, _, a, b, next⟩
    · exact .done v
    · rw [JsProof.run, JsProof.tick_spec.mp a, drive, tick_iff.mp b]
      exact ih next

private theorem finished {attempt : Attempt} {out : Output Value}
    (pair : Agreement tr attempt (some out)) :
    ∃ v, out = observe v ∧ attempt = .done (.ret v) tr := by
  cases pair
  exact ⟨_, rfl, rfl⟩

theorem at_bound (shared : Shared ρ s e a) (p : Program) (tr : History) (n : Nat) :
    ∃ v, s.eval a = observe v ∧
      JsProof.run p (a.bound + n) (.eval ρ e [] tr) = .done (.ret v) tr := by
  have pair := same_budget (tr := tr) (.visit shared .nil) p (a.bound + n)
  rw [terminates] at pair
  exact finished pair

theorem result_iff (shared : Shared ρ s e a) {out : Completion} {calls : History} :
    JsProof.Exec p (.eval ρ e [] tr) out calls ↔
      ∃ v, out = .ret v ∧ calls = tr ∧ Exec s a (observe v) := by
  obtain ⟨w, eval, run⟩ := at_bound shared p tr 0
  have done := JsProof.sound run
  constructor
  · intro ex
    obtain ⟨eq, same⟩ := JsProof.deterministic ex done
    exact ⟨w, eq, same, exec_iff.mpr eval⟩
  · rintro ⟨v, rfl, rfl, ex⟩
    have eq : w = v := (Output.ret.inj (eval.symm.trans (exec_iff.mp ex))).1
    cases eq
    exact done

theorem iff_exec (shared : Shared ρ s e a) :
    JsProof.Exec p (.eval ρ e [] tr) (.ret v) tr ↔ Exec s a (observe v) := by
  constructor
  · intro h
    obtain ⟨w, eq, _, ex⟩ := (result_iff shared).mp h
    cases eq
    exact ex
  · intro h
    exact (result_iff shared).mpr ⟨v, rfl, rfl, h⟩

theorem output_iff (shared : Shared ρ s e a) (p : Program) (tr : History) {out : Output Value} :
    Exec s a out ↔ ∃ v, out = observe v ∧ JsProof.Exec p (.eval ρ e [] tr) (.ret v) tr := by
  constructor
  · intro ex
    obtain ⟨w, eval, run⟩ := at_bound shared p tr 0
    exact ⟨w, (exec_iff.mp ex).symm.trans eval, JsProof.sound run⟩
  · rintro ⟨v, rfl, ex⟩
    exact (iff_exec shared).mp ex
-- The executable embedding is parameterized by the accepted leaves.
-- M2 logical negation and M1 arithmetic negation are unrelated. Neither
-- negation nor nullish coalescing belongs to the shared syntax.
private def binary (op : Op) : Option Expr → Option Expr → Option Expr
  | some l, some r => some (.bin op l r)
  | _, _ => none

private def choice : Option Expr → Option Expr → Option Expr → Option Expr
  | some c, some l, some r => some (.cond c l r)
  | _, _, _ => none

def lower (leaf : A → Option Expr) : Tree A → Option Expr
  | .leaf x => leaf x
  | .bin .andOp l r => binary .andOp (lower leaf l) (lower leaf r)
  | .bin .orOp l r => binary .orOp (lower leaf l) (lower leaf r)
  | .cond c l r => choice (lower leaf c) (lower leaf l) (lower leaf r)
  | .neg _ | .bin .coalesce _ _ => none

def supported (leaf : A → Option Expr) : Tree A → Bool
  | .leaf x => (leaf x).isSome
  | .bin .andOp l r | .bin .orOp l r => supported leaf l && supported leaf r
  | .cond c l r => supported leaf c && supported leaf l && supported leaf r
  | .neg _ | .bin .coalesce _ _ => false

private theorem binary_some (op : Op) (l r : Option Expr) :
    (binary op l r).isSome = (l.isSome && r.isSome) := by
  cases l <;> cases r <;> rfl

private theorem choice_some (c l r : Option Expr) :
    (choice c l r).isSome = (c.isSome && l.isSome && r.isSome) := by
  cases c <;> cases l <;> cases r <;> rfl

theorem lower_supported (leaf : A → Option Expr) (tree : Tree A) :
    (lower leaf tree).isSome = supported leaf tree := by
  induction tree with
  | leaf | neg => rfl
  | bin op a b l r =>
    cases op with
    | coalesce => rfl
    | andOp | orOp => rw [lower, binary_some, l, r, supported]
  | cond c a b test l r => rw [lower, choice_some, test, l, r, supported]

-- A lowered tree satisfies the exact leaf premise used by map_eval.
-- Operator coverage additionally follows from lower_supported.
theorem lower_all {leaf : A → Option Expr} (h : lower leaf a = some e) :
    a.all (fun x => (leaf x).isSome) = true := by
  have ok : supported leaf a = true := by rw [← lower_supported, h]; rfl
  clear h
  induction a with
  | leaf => exact ok
  | neg => cases ok
  | bin op a b left right =>
    cases op with
    | coalesce => cases ok
    | andOp | orOp =>
      rw [supported, Bool.and_eq_true] at ok
      rw [Tree.all, Bool.and_eq_true]
      exact ⟨left ok.1, right ok.2⟩
  | cond c a b test left right =>
    rw [supported, Bool.and_eq_true, Bool.and_eq_true] at ok
    rw [Tree.all, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨test ok.1.1, left ok.1.2⟩, right ok.2⟩

private theorem binary_parts {op : Op} {a b : Option Expr} (h : binary op a b = some e) :
    ∃ l r, a = some l ∧ b = some r ∧ e = .bin op l r := by
  cases a <;> cases b <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

private theorem choice_parts {t a b : Option Expr} (h : choice t a b = some e) :
    ∃ c l r, t = some c ∧ a = some l ∧ b = some r ∧ e = .cond c l r := by
  cases t <;> cases a <;> cases b <;> cases h
  exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem lower_sound {leaf : A → Option Expr}
    (reads : ∀ x expr, leaf x = some expr → Shared ρ s expr (.leaf x))
    (h : lower leaf a = some e) : Shared ρ s e a := by
  induction a generalizing e with
  | leaf x => exact reads x e h
  | neg => cases h
  | bin op a b l r =>
    cases op with
    | coalesce => cases h
    | andOp =>
      rw [lower] at h
      obtain ⟨_, _, left, right, rfl⟩ := binary_parts h
      exact .andOp (l left) (r right)
    | orOp =>
      rw [lower] at h
      obtain ⟨_, _, left, right, rfl⟩ := binary_parts h
      exact .orOp (l left) (r right)
  | cond c a b test l r =>
    rw [lower] at h
    obtain ⟨_, _, _, condition, left, right, rfl⟩ := choice_parts h
    exact .cond (test condition) (l left) (r right)

-- A closed Tree Value has no environment requirements.
def literals : Interpreter Value Value := ⟨observe, .boolean⟩

def closed (tree : Tree Value) := lower (fun v => some (.lit v)) tree

theorem closed_shared {tree : Tree Value} (h : closed tree = some e) (ρ : Env) :
    Shared ρ literals e tree := by
  refine lower_sound (leaf := fun v => some (.lit v)) ?_ h
  intro x expr read
  cases read
  exact .lit rfl

-- Named leaves retain their source positions and use the exact M1 lookup.
-- The fallback is arbitrary since an unbound reference rejects the tree.
abbrev Named := Sum Value (String × Nat)

def namedExpr (ρ : Env) : Named → Option Expr
  | .inl v => some (.lit v)
  | .inr (x, pos) => (ρ.lookup x).map fun _ => .var x pos

def namedInterpreter (ρ : Env) (missing : String → Nat → Output Value) :
    Interpreter Named Value where
  read
    | .inl v => observe v
    | .inr (x, pos) =>
      match ρ.lookup x with
      | some v => observe v
      | none => missing x pos
  boolean := .boolean

theorem named_shared {tree : Tree Named} (h : lower (namedExpr ρ) tree = some e)
    (missing : String → Nat → Output Value) : Shared ρ (namedInterpreter ρ missing) e tree := by
  refine lower_sound ?_ h
  intro atom expr read
  cases atom with
  | inl v => cases read; exact .lit rfl
  | inr binding =>
    obtain ⟨x, pos⟩ := binding
    rw [namedExpr] at read
    cases found : ρ.lookup x with
    | none => rw [found] at read; cases read
    | some v =>
      rw [found] at read
      cases read
      apply Shared.var found
      simp only [namedInterpreter, found]

-- The M2 input grammar has one argument. Its Atom does not store a byte
-- offset on each read. A fixed offset is sufficient for the M1 step rule.
def atomExpr (name : String) (pos : Nat) : Atom → Option Expr
  | .input => some (.var name pos)
  | .lit (.big i) => some (.lit (.big i))
  | .lit (.flag b) => some (.lit (.boolean b))
  | _ => none

def withInput (v : Value) (other : Atom → Output Value) : Interpreter Atom Value where
  read
    | .input => observe v
    | .lit (.big i) => observe (.big i)
    | .lit (.flag b) => observe (.boolean b)
    | a => other a
  boolean := .boolean

theorem input_shared {tree : Tree Atom} {name : String} {pos : Nat}
    (bound : ρ.lookup name = some v) (h : lower (atomExpr name pos) tree = some e)
    (other : Atom → Output Value) : Shared ρ (withInput v other) e tree := by
  refine lower_sound ?_ h
  intro atom expr read
  cases atom with
  | input => cases read; exact .var bound rfl
  | lit v => cases v <;> cases read <;> exact .lit rfl
  | _ => cases read

theorem input_iff {tree : Tree Atom} {name : String} {pos : Nat} {input : Value}
    (bound : ρ.lookup name = some input) (h : lower (atomExpr name pos) tree = some e)
    (other : Atom → Output Value) :
    JsProof.Exec p (.eval ρ e [] tr) (.ret v) tr ↔
      Exec (withInput input other) tree (observe v) :=
  iff_exec (input_shared bound h other)

end JsProof.Values.Bridge
