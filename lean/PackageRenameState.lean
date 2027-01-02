import PackageRenameSyntax

/-!
A machine configuration includes the expressions still to be evaluated and
a possibly suspended callee. Match those as well as the current expression.
Argument values already evaluated agree exactly. Each suspended caller
retains the correspondence that belonged to its own scope.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.PackageRename

/-- Preserve argument values, multiplicity and the newest-first order. A
missing translation leaves a pre-existing history entry untouched. At every
new call the corresponding row is known to exist (see `entered`). -/
def history (names : Table) (tr : History) : History :=
  tr.map fun c => ⟨(names.lookup c.name).getD c.name, c.args⟩

/-- Equal observations at corresponding local bindings. Missing arguments
are observable too: absence on one side entails absence on the other. -/
structure Environments (locals : Table) (ρ σ : Env) : Prop where
  read : ∀ {x y}, Paired locals x y → ρ.lookup x = σ.lookup y

theorem Environments.extend {locals : Table} {ρ σ : Env} (env : Environments locals ρ σ)
    (x y : String) (v : Value) :
    Environments ((x,y) :: locals) ((x,v) :: ρ) ((y,v) :: σ) := by
  constructor
  intro a b same
  cases same with
  | here =>
    rw [List.lookup_cons, List.lookup_cons, show (x == x) = true from decide_eq_true rfl,
      show (y == y) = true from decide_eq_true rfl]
  | next left right tail =>
    rw [List.lookup_cons, List.lookup_cons, show (a == x) = false from decide_eq_false left,
      show (b == y) = false from decide_eq_false right]
    exact env.read tail

/-- Starting a function uses zip, so arguments may be shorter or longer
than the parameters. A missing tail leaves both environments empty there. -/
theorem Environments.parameters (left right : List String) (args : Args) :
    Environments (left.zip right) (left.zip args) (right.zip args) := by
  induction left generalizing right args with
  | nil => exact ⟨fun h => nomatch h⟩
  | cons x left ih =>
    cases right with
    | nil => exact ⟨fun h => nomatch h⟩
    | cons y right =>
      cases args with
      | nil => exact ⟨fun _ => rfl⟩
      | cons v vs => exact (ih right vs).extend x y v

inductive Frames (names : Table) : Frame → Frame → Prop where
  | neg : Frames names .neg .neg
  | left : Environments locals ρ σ → Expressions names locals e e' →
      Frames names (.left op e ρ) (.left op e' σ)
  | right : Frames names (.right op v) (.right op v)
  | branch : Environments locals ρ σ → Expressions names locals a a' →
      Expressions names locals b b' → Frames names (.branch a b ρ) (.branch a' b' σ)
  | bind : Environments locals ρ σ → Expressions names ((x,y) :: locals) b b' →
      Frames names (.bind x b ρ) (.bind y b' σ)
  | arg : Functions names f g → Environments locals ρ σ → Arguments names locals rest rest' →
      Frames names (.arg f rev rest ρ) (.arg g rev rest' σ)

inductive Stacks (names : Table) : Stack → Stack → Prop where
  | nil : Stacks names [] []
  | cons : Frames names a b → Stacks names k l → Stacks names (a :: k) (b :: l)

inductive States (names : Table) : State → State → Prop where
  | eval : Expressions names locals e e' → Environments locals ρ σ → Stacks names k l →
      States names (.eval ρ e k tr) (.eval σ e' l (history names tr))
  | resume : Stacks names k l →
      States names (.resume c k tr) (.resume c l (history names tr))

variable {names : Table} {p q : Program} {f g : Function}
  {s s' t t' : State} {k l : Stack}

theorem begun (fn : Functions names f g) (args : Args) :
    States names (start f args) (start g args) := by
  exact .eval fn.body (.parameters _ _ args) .nil

theorem entered (fn : Functions names f g) (args : Args) (stack : Stacks names k l)
    (tr : History) : States names (enter f args k tr) (enter g args l (history names tr)) := by
  have recorded : history names (⟨f.name,args⟩ :: tr) = ⟨g.name,args⟩ :: history names tr := by
    change Invocation.mk ((names.lookup f.name).getD f.name) args :: history names tr = _
    rw [fn.name]
    rfl
  unfold enter
  rw [← recorded]
  exact .eval fn.body (.parameters _ _ args) stack

theorem States.histories (aligned : States names s t) :
    t.history = history names s.history := by cases aligned <;> rfl

/-- The two machines either both stop taking steps (including ill-typed stuck
states) or both advance to corresponding configurations in one tick. -/
theorem ticks (link : Links names p q) (aligned : States names s t) :
    Option.Rel (States names) (tick p s) (tick q t) := by
  cases aligned with
  | @eval locals e e' ρ σ k l tr expr env stack =>
    cases expr with
    | lit => exact .some (.resume stack)
    | @var _ x y i j pair =>
      cases found : ρ.lookup x <;> simp only [tick, ← env.read pair, found]
      · exact .none
      · exact .some (.resume stack)
    | neg a => exact .some (.eval a env (.cons .neg stack))
    | bin a b => exact .some (.eval a env (.cons (.left env b) stack))
    | cond c a b => exact .some (.eval c env (.cons (.branch env a b) stack))
    | bind _ a b => exact .some (.eval a env (.cons (.bind env b) stack))
    | call row args =>
      obtain ⟨f,g,left,right,fn⟩ := link row
      simp only [tick, left, right, Option.map]
      cases args with
      | nil => exact .some (entered fn [] stack tr)
      | cons a tail => exact .some (.eval a env (.cons (.arg fn env tail) stack))
  | @resume k l c tr stack =>
    cases stack with
    | nil => exact .none
    | cons frame rest =>
      cases c with
      | rangeError => exact .some (.resume rest)
      | ret v =>
        cases frame with
        | neg =>
          cases v
          · exact .some (.resume rest)
          · exact .none
        | @left _ _ _ _ _ op env rhs =>
          cases op
          all_goals try exact .some (.eval rhs env (.cons .right rest))
          · cases truth : v.truth <;> simp only [tick, truth, Bool.false_eq_true, ite_false, ite_true]
            · exact .some (.resume rest)
            · exact .some (.eval rhs env rest)
          · cases truth : v.truth <;> simp only [tick, truth, Bool.false_eq_true, ite_false, ite_true]
            · exact .some (.eval rhs env rest)
            · exact .some (.resume rest)
        | @right op u =>
          cases result : calculate op u v <;> simp only [tick, result]
          · exact .none
          · exact .some (.resume rest)
        | branch env a b =>
          cases truth : v.truth <;> simp only [tick, truth, Bool.false_eq_true, ite_false, ite_true]
          · exact .some (.eval b env rest)
          · exact .some (.eval a env rest)
        | bind env body => exact .some (.eval body (env.extend _ _ v) rest)
        | arg fn env args =>
          cases args with
          | nil => exact .some (entered fn _ rest tr)
          | cons a tail => exact .some (.eval a env (.cons (.arg fn env tail) rest))

theorem step (link : Links names p q) (aligned : States names s t) (move : Step p s s') :
    ∃ t', Step q t t' ∧ States names s' t' := by
  have next := ticks link aligned
  rw [tick_spec.mp move] at next
  cases h : tick q t <;> rw [h] at next <;> cases next
  exact ⟨_, tick_spec.mpr h, by assumption⟩

theorem step_back (link : Links names p q) (aligned : States names s t) (move : Step q t t') :
    ∃ s', Step p s s' ∧ States names s' t' := by
  have next := ticks link aligned
  rw [tick_spec.mp move] at next
  cases h : tick p s <;> rw [h] at next <;> cases next
  exact ⟨_, tick_spec.mpr h, by assumption⟩

end JsProof.PackageRename
