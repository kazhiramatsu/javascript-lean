import Contracts

/-!
Correspondence for the closed module machine. Global calls use the linked
function table. Local reads use a separate list of binder pairs, newest first.
A parameter is paired by position and a local by its binding expression.
Locations describe the spelling in one file and have no effect on a step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.PackageRename

abbrev Table := List (String × String)

/-- Both lookups must stop at the same row. In particular, finding a match
deeper than the first occurrence on either side would be a capture. -/
inductive Paired : Table → String → String → Prop where
  | here : Paired ((x,y) :: rest) x y
  | next : x ≠ a → y ≠ b → Paired rest x y → Paired ((a,b) :: rest) x y

def sameLocal : Table → String → String → Bool
  | [], _, _ => false
  | (a,b) :: rest, x, y =>
    if x = a then decide (y = b) else if y = b then false else sameLocal rest x y

theorem sameLocal_iff {locals : Table} {x y : String} :
    sameLocal locals x y = true ↔ Paired locals x y := by
  constructor
  · induction locals with
    | nil => intro h; contradiction
    | cons pair rest ih =>
      obtain ⟨a,b⟩ := pair
      intro h
      rw [sameLocal] at h
      split at h
      · rename_i left
        cases left
        cases of_decide_eq_true h
        exact .here
      · rename_i left
        split at h
        · contradiction
        · rename_i right
          exact .next left right (ih h)
  · intro h
    induction h with
    | here => rw [sameLocal, ite_eq_left rfl, decide_eq_true rfl]
    | next left right _ ih => rw [sameLocal, ite_eq_right left, ite_eq_right right, ih]

abbrev Fresh (locals : Table) (x y : String) : Prop :=
  x ∉ locals.map Prod.fst ∧ y ∉ locals.map Prod.snd

-- Use explicit equality tests here. The generic String membership
-- decision in the standard library imports stronger axioms.
def freshLocal : Table → String → String → Bool
  | [], _, _ => true
  | (a,b) :: rest, x, y => decide (x ≠ a ∧ y ≠ b) && freshLocal rest x y

theorem freshLocal_iff {locals : Table} {x y : String} :
    freshLocal locals x y = true ↔ Fresh locals x y := by
  induction locals with
  | nil =>
    exact ⟨fun _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun _ => rfl⟩
  | cons pair rest ih =>
    obtain ⟨a,b⟩ := pair
    rw [freshLocal, Bool.and_eq_true_iff, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨⟨l,r⟩,left,right⟩
      exact ⟨fun h => (List.mem_cons.mp h).elim l left,
        fun h => (List.mem_cons.mp h).elim r right⟩
    · rintro ⟨l,r⟩
      exact ⟨⟨fun h => l (List.mem_cons.mpr (.inl h)),
               fun h => r (List.mem_cons.mpr (.inl h))⟩,
        fun h => l (.tail _ h), fun h => r (.tail _ h)⟩

mutual
  inductive Expressions (names : Table) : Table → Expr → Expr → Prop where
    | lit : Expressions names locals (.lit v) (.lit v)
    | var : Paired locals x y → Expressions names locals (.var x i) (.var y j)
    | neg : Expressions names locals a a' → Expressions names locals (.neg a) (.neg a')
    | bin : Expressions names locals a a' → Expressions names locals b b' →
        Expressions names locals (.bin op a b) (.bin op a' b')
    | cond : Expressions names locals c c' → Expressions names locals a a' →
        Expressions names locals b b' →
        Expressions names locals (.cond c a b) (.cond c' a' b')
    | bind : Fresh locals x y → Expressions names locals a a' →
        Expressions names ((x,y) :: locals) b b' →
        Expressions names locals (.bind x i a b) (.bind y j a' b')
    | call : names.lookup x = some y → Arguments names locals args args' →
        Expressions names locals (.call x i args) (.call y j args')

  inductive Arguments (names : Table) : Table → List Expr → List Expr → Prop where
    | nil : Arguments names locals [] []
    | cons : Expressions names locals a b → Arguments names locals as bs →
        Arguments names locals (a :: as) (b :: bs)
end

structure Functions (names : Table) (f g : Function) : Prop where
  name : names.lookup f.name = some g.name
  arity : f.params.length = g.params.length
  original : f.params.Nodup
  bundle : g.params.Nodup
  body : Expressions names (f.params.zip g.params) f.body g.body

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
  def sameExprAt (names locals : Table) : Expr → Expr → Bool
    | .lit v, .lit w => decide (v = w)
    | .var x _, .var y _ => sameLocal locals x y
    | .neg a, .neg b => sameExprAt names locals a b
    | .bin op a b, .bin op' a' b' =>
        op == op' && sameExprAt names locals a a' && sameExprAt names locals b b'
    | .cond c a b, .cond c' a' b' =>
        sameExprAt names locals c c' && sameExprAt names locals a a' && sameExprAt names locals b b'
    | .bind x _ a b, .bind y _ a' b' =>
        freshLocal locals x y && sameExprAt names locals a a' &&
          sameExprAt names ((x,y) :: locals) b b'
    | .call x _ args, .call y _ args' =>
        decide (names.lookup x = some y) && sameArgsAt names locals args args'
    | _, _ => false

  def sameArgsAt (names locals : Table) : List Expr → List Expr → Bool
    | [], [] => true
    | a :: as, b :: bs => sameExprAt names locals a b && sameArgsAt names locals as bs
    | _, _ => false
end

private theorem operator_eq {a b : Op} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

mutual
  theorem expression {locals : Table} {a b : Expr} (ok : sameExprAt names locals a b = true) :
      Expressions names locals a b := by
    cases a <;> cases b <;> try contradiction
    · cases (of_decide_eq_true ok : _ = _)
      exact .lit
    · exact .var (sameLocal_iff.mp ok)
    · exact .neg (expression ok)
    · obtain ⟨ab, c⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨op, a⟩ := Bool.and_eq_true_iff.mp ab
      cases operator_eq op
      exact .bin (expression a) (expression c)
    · obtain ⟨ab, c⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨cond, a⟩ := Bool.and_eq_true_iff.mp ab
      exact .cond (expression cond) (expression a) (expression c)
    · obtain ⟨ab, c⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨fresh, a⟩ := Bool.and_eq_true_iff.mp ab
      exact .bind (freshLocal_iff.mp fresh) (expression a) (expression c)
    · obtain ⟨name, args⟩ := Bool.and_eq_true_iff.mp ok
      exact .call (of_decide_eq_true name) (arguments args)
  termination_by structural a

  theorem arguments {locals : Table} {as bs : List Expr} (ok : sameArgsAt names locals as bs = true) :
      Arguments names locals as bs := by
    cases as <;> cases bs <;> try contradiction
    · exact .nil
    · obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
      exact .cons (expression head) (arguments tail)
  termination_by structural as
end

/-- Check arity before zipping so unused parameters cannot disappear. Check
uniqueness on each side separately, even when the names are never read. -/
def sameBody (names : Table) (leftParams rightParams : List String) (left right : Expr) : Bool :=
  decide (leftParams.length = rightParams.length ∧ leftParams.Nodup ∧ rightParams.Nodup) &&
    sameExprAt names (leftParams.zip rightParams) left right

def sameFunction (names : Table) (f g : Function) : Bool :=
  decide (names.lookup f.name = some g.name) && sameBody names f.params g.params f.body g.body

theorem function (ok : sameFunction names f g = true) : Functions names f g := by
  obtain ⟨name, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨params, body⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨arity, left, right⟩ := of_decide_eq_true params
  exact ⟨of_decide_eq_true name, arity, left, right, expression body⟩

end JsProof.PackageRename
