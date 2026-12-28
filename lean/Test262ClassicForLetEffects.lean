import Test262ClassicForCountDestructure
import Test262ClassicForDeepBindings

/-!
Non-strict identifier let in an expression initializer. The singleton member form reads a fresh own data property. The separate ASI branch has a false test and no observable body effects for every possible body semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForLet
open ClassicFor (Loop Execution Final skip always)
open ClassicForDeep (Cell)
open ForOf (Scalar Exit)
open ForOf.Lexical (Answer)
open ForOf.Sparse (Literal Read realm)

inductive Head where
  | identifier | assign (v : Scalar) | member
  deriving Lean.ToExpr

def next (old : Scalar) : Head → Scalar
  | .assign v => v
  | _ => old

def active (e : Head) : Loop Scalar :=
  ⟨fun s => (.ok (),next s e),skip,always,fun s => (.stop none none,s),skip⟩

def endOf (v : Scalar) : Final Scalar := ⟨.body,.stop none (some .undef),v⟩

inductive Evaluates (old : Scalar) : Head → Scalar → Prop
  | identifier : ForOf.Lexical.load ⟨.initialized (.primitive old.datum),[]⟩
      ForOf.Lexical.globals = some (.normal (.primitive old.datum)) →
      Evaluates old .identifier old
  | assign : (Cell.own false old).put false v = some (.own false v) →
      Evaluates old (.assign v) v
  | member {o : Objects.Object} : Literal [some (.primitive old.datum)] o →
      Read o 0 (.normal (.primitive old.datum),realm o) → Evaluates old .member old

theorem exact_head (old : Scalar) (e : Head) : Evaluates old e (next old e) := by
  cases e with
  | identifier => exact .identifier rfl
  | assign => exact .assign rfl
  | member =>
    have lit := (ClassicForCount.pull (.primitive old.datum)).1
    exact .member lit (ForOf.Sparse.slot_read (cell := some (.primitive old.datum)) lit
      (by change 0 < _;decide) rfl)

theorem breaks (old : Scalar) (e : Head) :
    Execution (active e) [] 1 old (endOf (next old e)) ∧
      (endOf (next old e)).statement = (.normal (some .undef),next old e) :=
  ⟨ClassicFor.early (e := .stop none none) (.ready rfl rfl) rfl rfl rfl rfl,rfl⟩

structure Block where
  initial : Scalar
  head : Head
  expected : Answer
  deriving Lean.ToExpr

def Block.agrees (b : Block) :=
  decide (Answer.normal (.primitive (next b.initial b.head).datum) = b.expected)

structure Block.Success (old : Scalar) (b : Block) : Prop where
  assigned : (Cell.own false old).put false b.initial = some (.own false b.initial)
  evaluated : Evaluates b.initial b.head (next b.initial b.head)
  one : Execution (active b.head) [] 1 b.initial (endOf (next b.initial b.head))
  post : Answer.normal (.primitive (next b.initial b.head).datum) = b.expected

inductive Runs : Scalar → List Block → Scalar → Prop
  | nil : Runs s [] s
  | cons : Block.Success s b → Runs (next b.initial b.head) bs t → Runs s (b::bs) t

def finalValue : Scalar → List Block → Scalar
  | s,[] => s
  | _,b :: bs => finalValue (next b.initial b.head) bs

theorem runs_iff {bs : List Block} (s : Scalar) :
    bs.all Block.agrees = true ↔ Runs s bs (finalValue s bs) := by
  induction bs generalizing s with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true]
    constructor
    · rintro ⟨ok,more⟩
      exact .cons ⟨rfl,exact_head _ _,(breaks _ _).1,of_decide_eq_true ok⟩ ((ih _).mp more)
    · intro ok
      cases ok with
      | cons h more => exact ⟨decide_eq_true h.post,(ih _).mpr more⟩

def cold {S : Type} (body : S → Exit × S) : Loop S :=
  ⟨skip,skip,fun s => (.ok (.primitive (.flag false)),s),body,skip⟩

theorem never {S : Type} (body : S → Exit × S) (s : S) :
    Execution (cold body) [] 1 s ⟨.test,.normal (some .undef),s⟩ :=
  ClassicFor.false_guard (.ready rfl rfl) rfl rfl

def after : Option Scalar → Scalar × Cell
  | none => (.undef,.missing)
  | some v => (v,.own true v)

theorem global_write (v : Scalar) :
    Cell.missing.put false v = some (after (some v)).2 ∧
    Cell.missing.put true v = none := ⟨rfl,rfl⟩

end JsProof.Test262.ClassicForLet
