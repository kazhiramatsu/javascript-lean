import Contracts

/-!
Structural correspondence for the closed module machine. Positions describe
the spelling of one file, and exports select public entry points. Neither
affects a machine step. Local names and argument order still matter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.PackageRename

abbrev Table := List (String × String)

mutual
  inductive Expressions (names : Table) : Expr → Expr → Prop where
    | lit : Expressions names (.lit v) (.lit v)
    | var : Expressions names (.var x i) (.var x j)
    | neg : Expressions names a a' → Expressions names (.neg a) (.neg a')
    | bin : Expressions names a a' → Expressions names b b' →
        Expressions names (.bin op a b) (.bin op a' b')
    | cond : Expressions names c c' → Expressions names a a' → Expressions names b b' →
        Expressions names (.cond c a b) (.cond c' a' b')
    | bind : Expressions names a a' → Expressions names b b' →
        Expressions names (.bind x i a b) (.bind x j a' b')
    | call : names.lookup x = some y → Arguments names args args' →
        Expressions names (.call x i args) (.call y j args')

  inductive Arguments (names : Table) : List Expr → List Expr → Prop where
    | nil : Arguments names [] []
    | cons : Expressions names a b → Arguments names as bs →
        Arguments names (a :: as) (b :: bs)
end

structure Functions (names : Table) (f g : Function) : Prop where
  name : names.lookup f.name = some g.name
  params : f.params = g.params
  body : Expressions names f.body g.body

/-- All names admitted by the correspondence must resolve, including calls
in unchosen branches. This hypothesis allows unrelated private functions. -/
def Links (names : Table) (p q : Program) : Prop :=
  ∀ {x y}, names.lookup x = some y →
    ∃ f g, lookup p x = some f ∧ lookup q y = some g ∧ Functions names f g

variable {names : Table} {p q : Program} {x y : String} {f g : Function}

theorem Links.entry (link : Links names p q) (row : names.lookup x = some y)
    (left : lookup p x = some f) (right : lookup q y = some g) : Functions names f g := by
  obtain ⟨a, b, la, rb, same⟩ := link row
  cases Option.some.inj (la.symm.trans left)
  cases Option.some.inj (rb.symm.trans right)
  exact same

mutual
  def sameExpr (names : Table) : Expr → Expr → Bool
    | .lit v, .lit w => decide (v = w)
    | .var x _, .var y _ => decide (x = y)
    | .neg a, .neg b => sameExpr names a b
    | .bin op a b, .bin op' a' b' =>
        op == op' && sameExpr names a a' && sameExpr names b b'
    | .cond c a b, .cond c' a' b' =>
        sameExpr names c c' && sameExpr names a a' && sameExpr names b b'
    | .bind x _ a b, .bind y _ a' b' =>
        decide (x = y) && sameExpr names a a' && sameExpr names b b'
    | .call x _ args, .call y _ args' =>
        decide (names.lookup x = some y) && sameArgs names args args'
    | _, _ => false

  def sameArgs (names : Table) : List Expr → List Expr → Bool
    | [], [] => true
    | a :: as, b :: bs => sameExpr names a b && sameArgs names as bs
    | _, _ => false
end

private theorem operator_eq {a b : Op} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

mutual
  theorem expression {a b : Expr} (ok : sameExpr names a b = true) : Expressions names a b := by
    cases a <;> cases b <;> try contradiction
    · cases (of_decide_eq_true ok : _ = _)
      exact .lit
    · cases (of_decide_eq_true ok : _ = _)
      exact .var
    · exact .neg (expression ok)
    · obtain ⟨ab, c⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨op, a⟩ := Bool.and_eq_true_iff.mp ab
      cases operator_eq op
      exact .bin (expression a) (expression c)
    · obtain ⟨ab, c⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨cond, a⟩ := Bool.and_eq_true_iff.mp ab
      exact .cond (expression cond) (expression a) (expression c)
    · obtain ⟨ab, c⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨x, a⟩ := Bool.and_eq_true_iff.mp ab
      cases of_decide_eq_true x
      exact .bind (expression a) (expression c)
    · obtain ⟨name, args⟩ := Bool.and_eq_true_iff.mp ok
      exact .call (of_decide_eq_true name) (arguments args)
  termination_by structural a

  theorem arguments {as bs : List Expr} (ok : sameArgs names as bs = true) :
      Arguments names as bs := by
    cases as <;> cases bs <;> try contradiction
    · exact .nil
    · obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
      exact .cons (expression head) (arguments tail)
  termination_by structural as
end

def sameFunction (names : Table) (f g : Function) : Bool :=
  decide (names.lookup f.name = some g.name) && decide (f.params = g.params) &&
    sameExpr names f.body g.body

theorem function (ok : sameFunction names f g = true) : Functions names f g := by
  obtain ⟨head, body⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨name, params⟩ := Bool.and_eq_true_iff.mp head
  exact ⟨of_decide_eq_true name, of_decide_eq_true params, expression body⟩

end JsProof.PackageRename
