import Test262ChainOperandLex

/-!
Two source fractions, rounded independently. The ternary follows the existing conditional evaluator. A successful comparison forces the numeric branch and exact equality of the rounded numbers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainOperand
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops run Runs run_iff)
open Objects.Iteration

namespace Point

structure Fraction where
  coeff : Nat
  exponent : Int
  deriving Lean.ToExpr

structure Choice where
  condition : Bool
  middle : Fraction
  expected : Fraction
  deriving Lean.ToExpr

def conditional : Bool → Lex.Tokens → Option Choice
  | b,⟨.question,_,_⟩::⟨.fraction x e,_,_⟩::⟨.colon,_,_⟩::⟨.word "false",_,_⟩::
      ⟨.semi,_,_⟩::⟨.word "assert",_,_⟩::⟨.dot,_,_⟩::⟨.word "sameValue",_,_⟩::
      ⟨.lp,_,_⟩::⟨.fraction y f,_,_⟩::⟨.comma,_,_⟩::⟨.word "value",_,_⟩::
      ⟨.rp,_,_⟩::⟨.semi,_,_⟩::[] => some ⟨b,⟨x,e⟩,⟨y,f⟩⟩
  | _,_ => none

def parse : Lex.Tokens → Option Choice
  | ⟨.word "true",_,_⟩::ts => conditional true ts
  | ⟨.word "false",_,_⟩::ts => conditional false ts
  | _ => none

def Fraction.value (x : Fraction) := Decimal.ofParts false x.coeff x.exponent

def Mathematically (x : Fraction) (v : Number) :=
  x.coeff < 10^20 ∧ x.exponent.natAbs ≤ 4096 ∧
  Decimal.Rounded false (Decimal.parts x.coeff x.exponent).1
    (Decimal.parts x.coeff x.exponent).2 v

theorem value_iff {x v} : Fraction.value x = some v ↔ Mathematically x v :=
  Decimal.ofParts_iff ..

def read (d : Datum) (h : Heap Unit) : Option (Outcome Unit V) := some (.normal (.primitive d),h)

def expression (condition : Bool) (x : Number) : Values.Tree Datum :=
  .cond (.leaf (.flag condition)) (.leaf (.number x)) (.leaf (.flag false))

theorem branch (b : Bool) (x : Number) (h : Heap Unit) :
    ValueChoice.eval read (expression b x) h =
      some (.normal (if b then .primitive (.number x) else flag false),h) := by
  cases b <;> rfl

def noHeap : Heap Unit := ⟨[],()⟩

def check (p : Choice) :=
  match p.middle.value,p.expected.value with
  | some x,some y =>
    match ValueChoice.eval read (expression p.condition x) noHeap with
    | some (.normal v,_) => decide (v = Objects.Value.primitive (.number y))
    | _ => false
  | _,_ => false

def Valid (p : Choice) :=
  p.condition = true ∧ ∃ x, Mathematically p.middle x ∧ Mathematically p.expected x

theorem check_iff {p} : check p = true ↔ Valid p := by
  constructor
  · intro ok
    unfold check at ok
    cases lhs : p.middle.value with
    | none => rw [lhs] at ok;cases ok
    | some x =>
      cases rhs : p.expected.value with
      | none => rw [lhs,rhs] at ok;cases ok
      | some y =>
        rw [lhs,rhs] at ok
        dsimp only at ok
        rw [branch] at ok
        cases decision : p.condition with
        | false => rw [decision] at ok;cases ok
        | true =>
          rw [decision] at ok
          have eq : Objects.Value.primitive (.number x) = .primitive (.number y) :=
            of_decide_eq_true ok
          cases eq
          exact ⟨decision,x,value_iff.mp lhs,value_iff.mp rhs⟩
  · rintro ⟨b,x,a,c⟩
    rw [check,value_iff.mpr a,value_iff.mpr c]
    dsimp only
    rw [branch,b]
    exact decide_eq_true (Eq.refl (Objects.Value.primitive (.number x)))

theorem selected {p} (ok : check p = true) (h : Heap Unit) :
    ∃ x, Mathematically p.middle x ∧ Mathematically p.expected x ∧
      ValueChoice.Runs read (expression p.condition x) h (.normal (.primitive (.number x)),h) := by
  obtain ⟨b,x,a,c⟩ := check_iff.mp ok
  refine ⟨x,a,c,(ValueChoice.eval_iff ..).mp ?_⟩
  rw [branch,b]
  rfl

end Point

end JsProof.Test262.ChainOperand
