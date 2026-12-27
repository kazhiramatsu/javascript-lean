import Test262StringWithEnv

/-! The same immutable descriptor is observed before and after a
direct write, an identifier assignment inside with and a postfix
increment. The discarded addition has an exact binary64 result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringWith
open Objects
open Values (Number Datum Text)
open StringScripts (World getter)
open StringLocked (Locked)
open Objects.Compound.Env

structure Program where
  text : Text
  initially : Datum
  put : Datum
  first : Datum
  via : Datum
  second : Datum
  last : Datum
  deriving Lean.ToExpr

def num (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def Fits (n : Nat) :=
  (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
    (Number.ofNat (n+1)).finiteUnits = some (false,n*2^1074+2^1074)

theorem successor {n : Nat} (small : n+1 ≤ 2^53) : Fits n := by
  refine ⟨Number.natural_exact (Nat.le_trans (Nat.le_succ n) small),?_⟩
  rw [Number.natural_exact small,Nat.succ_mul]

def Tested (h : World) (i : ObjectId) (n : Nat) (d : Datum) :=
  Get getter h i Assign.lengthKey (.object i) 1 (.normal (num n),h) ∧
    Harness.strict (.number (.ofNat n)) d = true

def Assigned (h : World) (i : ObjectId) (v : Objects.Value) :=
  Set getter h i Assign.lengthKey v (.object i) 1 (.normal false,h) ∧
    (set getter h i Assign.lengthKey v (.object i) 1).map (Compound.setResult false) =
      some (.normal (),h)

def Run (p : Program) (h : World) (i : ObjectId) :=
  let n := p.text.length
  Locked h i Assign.lengthKey (num n) ∧
    Tested h i n p.initially ∧
    Assigned h i (.primitive p.put) ∧
    Tested h i n p.first ∧
    (∀ outer, Resolves context h (.object i true :: outer) (.normal (some (.object i true)),h)) ∧
    write context h (.object i true) (.primitive p.via) = some (.normal (),h) ∧
    Tested h i n p.second ∧
    Get getter h i Assign.lengthKey (.object i) 1 (.normal (num n),h) ∧
    Fits n ∧ Assigned h i (num (n+1)) ∧
    Tested h i n p.last

def inspect (p : Program) (h : World) (i : ObjectId) : Bool :=
  let n := p.text.length
  decide (StringLocked.value h i Assign.lengthKey = some (num n)) &&
    (match search h i mask h.nodes.length with | some none => true | _ => false) &&
    decide (n+1 ≤ 2^53) &&
    Harness.strict (.number (.ofNat n)) p.initially &&
    Harness.strict (.number (.ofNat n)) p.first &&
    Harness.strict (.number (.ofNat n)) p.second &&
    Harness.strict (.number (.ofNat n)) p.last

theorem inspected {p : Program} (ok : inspect p h i = true) : Run p h i := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨value,maskOk⟩,small⟩,a⟩,b⟩,c⟩,d⟩ := ok
  have locked := StringLocked.value_iff.mp value
  have clear : Clear h i := by
    apply search_iff.mpr
    split at maskOk <;> first | assumption | cases maskOk
  have blocked (rhs : Objects.Value) : Assigned h i rhs :=
    ⟨(direct locked rhs).1,(direct locked rhs).2.1⟩
  have resolved := with_scope locked clear
  have observed := locked.read getter
  exact ⟨locked,⟨observed,a⟩,blocked _,⟨observed,b⟩,
    fun outer => (resolved outer .undef).1,(resolved [] _).2,
    ⟨observed,c⟩,observed,successor small,blocked _,⟨observed,d⟩⟩

def check (p : Program) :=
  match StringCreation.invoke StringCreation.initial ⟨true,.value (.text p.text)⟩ with
  | some (.normal (.object i),h) => inspect p h i
  | _ => false

def Verified (p : Program) := ∃ i h, StringCreation.Invoked StringCreation.initial
    ⟨true,.value (.text p.text)⟩ (.normal (.object i),h) ∧ Run p h i

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next i h hit => exact ⟨i,h,StringCreation.invoke_iff.mp hit,inspected ok⟩
  next => cases ok

end JsProof.Test262.StringWith
