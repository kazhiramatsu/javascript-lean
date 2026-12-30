import Test262ClassLabelsOrder

/-!
Cover every indexed comparison once. A static block runs in the class constructor context, while the field initializer installs a nonconstructible arrow before the explicit instance call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassLabels
open JsProof.Objects
open JsProof.Values (Text Number)
open GeneratorMeta (V key flag num ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken textToken)

namespace Order

abbrev Answer := Nat × Text
def check (s : State) (q : Answer) :=
  decide (s.array.own (Assign.indexKey q.1) = some (.fresh (.primitive (.text q.2))))

def valid (s : State) : Nat → List Answer → Bool
  | i,[] => decide (i = s.next)
  | i,q::qs => decide (q.1 = i) && check s q && valid s (i+1) qs

inductive Checked (s : State) : Nat → List Answer → Prop where
  | done : i = s.next → Checked s i []
  | next : q.1 = i → s.array.own (Assign.indexKey q.1) = some (.fresh (.primitive (.text q.2))) →
      Checked s (i+1) qs → Checked s i (q::qs)

theorem valid_iff {s i qs} : valid s i qs = true ↔ Checked s i qs := by
  induction qs generalizing i with
  | nil =>
    rw [valid,decide_eq_true_eq]
    exact ⟨Checked.done,fun h => by cases h;assumption⟩
  | cons q qs ih =>
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,check,decide_eq_true_eq,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨⟨idx,hit⟩,more⟩;exact .next idx hit more
    · intro ok; cases ok with
      | next idx hit more => exact ⟨⟨idx,hit⟩,more⟩

theorem Checked.access {s i q qs} (ok : Checked s i (q::qs)) :
    Get FunctionNew.deny (world s) 3 (Assign.indexKey i) (.object 3) 1
      (.normal (.primitive (.text q.2)),world s) := by
  cases ok with
  | next idx hit more =>
    rw [idx] at hit
    exact ⟨_,.own rfl hit,.data⟩

theorem Checked.size {s i qs} (ok : Checked s i qs) : i + qs.length = s.next := by
  induction ok with
  | done eq => exact eq
  | next _ _ _ ih => rw [List.length_cons,Nat.add_succ,← Nat.succ_add];exact ih

def accepts (es : List Item) (qs : List Answer) :=
  decide (0 < es.length ∧ es.length ≤ Arrays.maxLength) &&
    valid (run entry es) 0 qs

def Ordered (es : List Item) (qs : List Answer) :=
  0 < es.length ∧ es.length ≤ Arrays.maxLength ∧ Issued entry es ∧
    Checked (run entry es) 0 qs

theorem order_iff {es qs} : accepts es qs = true ↔ Ordered es qs := by
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq,valid_iff]
  constructor
  · rintro ⟨⟨nonempty,counted⟩,checks⟩
    exact ⟨nonempty,counted,issued stable (by change 0 + _ ≤ _; rw [Nat.zero_add]; exact counted),checks⟩
  · rintro ⟨nonempty,counted,_,checks⟩
    exact ⟨⟨nonempty,counted⟩,checks⟩

end Order

/-- Only an IdentifierReference is inspected by the special arguments rule.
Break and continue instead consume LabelIdentifier. -/
inductive Use where
  | label | target | reference
  deriving DecidableEq

def contains (use : Use) (name : String) := decide (use = .reference ∧ name = "arguments")

theorem distinctions : contains .reference label = true ∧
    contains .target label = false ∧ contains .label label = false := ⟨rfl,rfl,rfl⟩

inductive Phase where
  | staticBlock | arrowField
  deriving DecidableEq, Repr, Lean.ToExpr

namespace Class
open FunctionNew (Store deny)
def shell : Store := TargetSuper.fresh TargetSuper.origin "C" 0 ⟨[{}, {prototype := some 0}],()⟩
def receiver : Object := FunctionNew.Base.fresh 0 (.object 2)
def arrow := GeneratorMeta.fn 1 "x" 0
def withField := receiver.put (key "x") (.fresh (.object 5))
def prepared := ((((shell.allocate receiver).2).allocate arrow).2).setNode 4 withField

def field : FunctionNew.Base.Body Unit := fun id h => do
  let o ← h.node id
  let (arrowId,t) := h.allocate arrow
  let result ← Properties.define o (key "x") (.full (.fresh (.object arrowId)))
  pure (.normal .undef,t.setNode id result)

def Started : Phase → Prop
  | .staticBlock =>
    shell.node 3 = some (TargetSuper.constructor "C" 0 1 2) ∧ shell.node 4 = none
  | .arrowField =>
    FunctionNew.Base.Constructed deny field 0 3 1 shell (.normal (.object 4),prepared) ∧
    Get deny prepared 4 (key "x") (.object 4) 1 (.normal (.object 5),prepared) ∧
    prepared.node 5 = some arrow ∧ arrow.own (key "prototype") = none

theorem started (phase : Phase) : Started phase := by
  cases phase with
  | staticBlock => exact ⟨rfl,rfl⟩
  | arrowField => exact ⟨FunctionNew.Base.construct_iff.mp rfl,get_iff.mpr rfl,rfl,rfl⟩
end Class

structure Tests where
  breaks : Nat
  resumes : Nat
  text : Text
  deriving Repr, Lean.ToExpr

def tests (limit : Nat) (value : Text) (expected : Tests) :=
  decide (limit ≤ 2^53 ∧ expected.breaks = 1 ∧ expected.resumes = limit ∧ expected.text = value)

def active (limit : Nat) := ((counted limit).run (0,0)).final

structure Ran (phase : Phase) (limit : Nat) (value : Text) (expected : Tests) : Prop where
  begin : Class.Started phase
  breakStep : ClassicFor.Execution forever.machine forever.labels 1 0
    ⟨.body,preceding false 0,1⟩
  afterBreak : ClassicForLabel.discharge (some label) (preceding false 0) =
    .normal (some (.num 1))
  correct : Numeric limit
  first : CountedLoop.Increment 0
  next : ClassicFor.Execution (counted limit).machine [label] (limit+1) (0,0) (active limit)
  afterContinue : (active limit).state = (limit,limit)
  checkedBreak : expected.breaks = 1
  checkedContinue : expected.resumes = (active limit).state.2
  checkedText : expected.text = value

theorem labels {limit value expected} (phase : Phase) (yes : tests limit value expected = true) :
    Ran phase limit value expected := by
  obtain ⟨bound,first,second,last⟩ := of_decide_eq_true yes
  obtain ⟨go,same,_⟩ := counted_steps limit
  exact ⟨Class.started phase,(first_stop _).1,(first_stop _).2,accurate bound,
    CountedLoop.exact_increment (by decide),go,same,first,
    second.trans (congrArg Prod.snd same.symm),last⟩

end JsProof.Test262.ClassLabels
