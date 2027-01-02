import FlowJumpGroupLabels

/-!
A classic for-loop updates after the jump. The while and do-while
forms increment before the body. A nested loop starts a new label
set and can transfer directly to an outer target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpGroupComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open Values (Number Text)
open JumpGroup (Atom Act Inner Numeric Job Form Command successor)
variable {x y : Work} {a b : Act} {ls : List String} {s t : World}
  {r : TryFlow.Result Atom} {n fuel : Nat} {target : String} {msg : Text}
  {c : Command} {p q : JumpGroup.Program}

def condition (name : Index) (limit : Nat) : Code World Bool :=
  .read fun s => fetch (JumpGroup.read name s) fun n =>
    require (n ≤ 2^53 ∧ limit ≤ 2^53) (.done (decide (n < limit)))

theorem condition_eq (name limit s) : effect (condition name limit) s =
    (JumpGroup.test name limit s).map fun b => (b,s) := by
  rw [condition,effect,Flow.Linear.lookup,JumpGroup.test]
  cases JumpGroup.read name s with
  | none => rfl
  | some n =>
    dsimp only [Bind.bind,Option.bind]
    rw [require_eq]
    cases (guard (n ≤ 2^53 ∧ limit ≤ 2^53) : Option Unit) <;> rfl

def repeated (name : Index) (limit : Nat) (form : Form) (body : Work) (ls : List String) :
    Actions World Atom where
  test := condition name limit
  body := JumpRoute.adapt ls (match form with
    | .classic => body
    | .pre | .post => follow before body)
  update := match form with
    | .classic => bump name
    | .pre | .post => .done ()

theorem repeated_model (ok : Implements x a) (name limit form ls) :
    Models (repeated name limit form x ls) (JumpGroup.repeatWith name limit form a ls) := by
  cases form with
  | classic => exact ⟨condition_eq name limit,JumpRoute.adapt_eq ok ls,bump_eq name⟩
  | pre | post => exact ⟨condition_eq name limit,JumpRoute.adapt_eq (followed before_eq ok) ls,
    fun _ => rfl⟩

def innerBody : Inner → Work
  | .cross left right quit => follow count
      (follow (branch .i 0 left) (follow (branch .i 1 right) (stop quit)))
  | .pair _ out localName msg => follow count
      (follow (branch .j 1 out) (follow (resume localName) (poison msg)))

theorem inner_eq (a : Inner) : Implements (innerBody a) a.body := by
  cases a with
  | cross left right quit =>
    exact followed count_eq (followed (branch_eq .i 0 left)
      (followed (branch_eq .i 1 right) (fun _ => rfl)))
  | pair _ out name msg =>
    exact followed count_eq (followed (branch_eq .j 1 out)
      (followed (fun _ => rfl) (fun _ => rfl)))

def inner (a : Inner) : List String → Actions World Atom :=
  match a with
  | .cross .. => JumpRoute.simple true (innerBody a)
  | .pair n .. => repeated .j n .classic (innerBody a)

theorem inner_model (a : Inner) (ls) : Models (inner a ls) (a.model ls) := by
  cases a with
  | cross l r q => exact JumpRoute.simple_eq (inner_eq (.cross l r q)) true ls
  | pair n o i msg => exact repeated_model (inner_eq (.pair n o i msg)) .j n .classic ls

def body : Numeric → Work
  | .direct _ target msg => increment target msg
  | .nested labels a => .read fun s => .write (a.init s)
      (wrap labels (drive (inner a) true a.fuel) [])

theorem body_eq (op : Numeric) : Implements (body op) op.body := by
  cases op with
  | direct _ target msg => exact increment_eq target msg
  | nested labels a =>
    intro s
    exact wrap_eq (drive_eq (inner_model a) true a.fuel) labels [] (a.init s)

def model (op : Numeric) (n : Nat) := repeated .i n op.form (body op)

def numeric (op : Numeric) (n : Nat) (ls : List String) : Work :=
  .read fun s => .write (JumpGroup.write .i 0 s)
    (wrap ls (drive (model op n) op.form.first (op.fuel n)) [])

theorem numeric_eq (op : Numeric) (n ls) : Implements (numeric op n ls) (op.action n ls) :=
  fun s => wrap_eq (drive_eq (repeated_model (body_eq op) .i n op.form)
      op.form.first (op.fuel n)) ls [] (JumpGroup.write .i 0 s)

theorem exact_count (form : Form) (known : target ∈ ls) (s : World)
    (fits : n ≤ 2^53) (positive : 0 < n) :
    ∃ v, Trace (numeric (.direct form target msg) n ls) {s with count := 0}
      (.normal (some v)) (JumpGroup.atIndex s n) ∧
      ∀ fuel, effect (pump (model (.direct form target msg) n ls) fuel form.first .undef)
        (JumpGroup.atIndex s 0) =
          if n+1 ≤ fuel then some (.normal (some v),JumpGroup.atIndex s n) else none := by
  obtain ⟨v,path,all⟩ := JumpGroup.exact_count known msg s form fits positive
  exact ⟨_,trace_iff.mpr ((numeric_eq _ _ _ _).trans path),
    fun fuel => (pump_eq (repeated_model (increment_eq target msg) .i n form ls)
      fuel form.first .undef (JumpGroup.atIndex s 0)).trans (all fuel)⟩

end JsProof.Test262.JumpGroupComposition
