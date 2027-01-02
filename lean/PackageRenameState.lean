import PackageRenameSyntax

/-!
A machine configuration includes the expressions still to be evaluated and
a possibly suspended callee. Match those as well as the current expression.
Arguments already evaluated and all caller environments stay unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.PackageRename

/-- Preserve argument values, multiplicity and the newest-first order. A
missing translation leaves a pre-existing history entry untouched. At every
new call the corresponding row is known to exist (see `entered`). -/
def history (names : Table) (tr : History) : History :=
  tr.map fun c => ⟨(names.lookup c.name).getD c.name, c.args⟩

inductive Frames (names : Table) : Frame → Frame → Prop where
  | neg : Frames names .neg .neg
  | left : Expressions names e e' → Frames names (.left op e ρ) (.left op e' ρ)
  | right : Frames names (.right op v) (.right op v)
  | branch : Expressions names a a' → Expressions names b b' →
      Frames names (.branch a b ρ) (.branch a' b' ρ)
  | bind : Expressions names b b' → Frames names (.bind x b ρ) (.bind x b' ρ)
  | arg : Functions names f g → Arguments names rest rest' →
      Frames names (.arg f rev rest ρ) (.arg g rev rest' ρ)

inductive Stacks (names : Table) : Stack → Stack → Prop where
  | nil : Stacks names [] []
  | cons : Frames names a b → Stacks names k l → Stacks names (a :: k) (b :: l)

inductive States (names : Table) : State → State → Prop where
  | eval : Expressions names e e' → Stacks names k l →
      States names (.eval ρ e k tr) (.eval ρ e' l (history names tr))
  | resume : Stacks names k l →
      States names (.resume c k tr) (.resume c l (history names tr))

variable {names : Table} {p q : Program} {f g : Function}
  {s s' t t' : State} {k l : Stack}

theorem begun (fn : Functions names f g) (args : Args) :
    States names (start f args) (start g args) := by
  unfold start
  rw [← fn.params]
  exact .eval fn.body .nil

theorem entered (fn : Functions names f g) (args : Args) (stack : Stacks names k l)
    (tr : History) : States names (enter f args k tr) (enter g args l (history names tr)) := by
  have recorded : history names (⟨f.name,args⟩ :: tr) = ⟨g.name,args⟩ :: history names tr := by
    change Invocation.mk ((names.lookup f.name).getD f.name) args :: history names tr = _
    rw [fn.name]
    rfl
  unfold enter
  rw [← fn.params, ← recorded]
  exact .eval fn.body stack

theorem States.histories (aligned : States names s t) :
    t.history = history names s.history := by cases aligned <;> rfl

/-- The two machines either both stop taking steps (including ill-typed stuck
states) or both advance to corresponding configurations in one tick. -/
theorem ticks (link : Links names p q) (aligned : States names s t) :
    Option.Rel (States names) (tick p s) (tick q t) := by
  cases aligned with
  | @eval e e' k l ρ tr expr stack =>
    cases expr with
    | lit => exact .some (.resume stack)
    | @var x i j =>
      cases found : ρ.lookup x <;> simp only [tick, found]
      · exact .none
      · exact .some (.resume stack)
    | neg a => exact .some (.eval a (.cons .neg stack))
    | bin a b => exact .some (.eval a (.cons (.left b) stack))
    | cond c a b => exact .some (.eval c (.cons (.branch a b) stack))
    | bind a b => exact .some (.eval a (.cons (.bind b) stack))
    | call row args =>
      obtain ⟨f,g,left,right,fn⟩ := link row
      simp only [tick, left, right, Option.map]
      cases args with
      | nil => exact .some (entered fn [] stack tr)
      | cons a tail => exact .some (.eval a (.cons (.arg fn tail) stack))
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
        | @left b b' op ρ rhs =>
          cases op
          all_goals try exact .some (.eval rhs (.cons .right rest))
          · cases truth : v.truth <;> simp only [tick, truth, Bool.false_eq_true, ite_false, ite_true]
            · exact .some (.resume rest)
            · exact .some (.eval rhs rest)
          · cases truth : v.truth <;> simp only [tick, truth, Bool.false_eq_true, ite_false, ite_true]
            · exact .some (.eval rhs rest)
            · exact .some (.resume rest)
        | @right op u =>
          cases result : calculate op u v <;> simp only [tick, result]
          · exact .none
          · exact .some (.resume rest)
        | branch a b =>
          cases truth : v.truth <;> simp only [tick, truth, Bool.false_eq_true, ite_false, ite_true]
          · exact .some (.eval b rest)
          · exact .some (.eval a rest)
        | bind body => exact .some (.eval body rest)
        | arg fn args =>
          cases args with
          | nil => exact .some (entered fn _ rest tr)
          | cons a tail => exact .some (.eval a (.cons (.arg fn tail) rest))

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
