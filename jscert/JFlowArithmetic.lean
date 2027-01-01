import JFlowComma
import JModelNumbers

/-!
Numeric operators can be nested across expression boundaries. We track
all successful returns and retain every exceptional result in the
state correspondence. The source and replay heaps need only agree
through the supplied observation map.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Exponent
open JsProof.Flow JsProof.Test262 Comma
variable {sys : Machine} {m : Module} {view : View} {x y : Val}

inductive Scalar : Val → Prop where
  | int (z : Int) : Scalar (big z)
  | real (n : Values.Number) : Scalar (number n)

def result (r : Except BinaryScript.Fault Int) : Reply :=
  reply (r.map big)

theorem integers (a b : Int) :
    (BinaryScript.Big.run .exp a b).map result = powerBig a b := by
  rw [BinaryScript.Big.run,powerBig]
  by_cases neg : b < 0
  · rw [ite_eq_left neg,ite_eq_left neg]; rfl
  rw [ite_eq_right neg,ite_eq_right neg]
  by_cases zero : a = 0
  · rw [ite_eq_left zero,ite_eq_left zero]; rfl
  rw [ite_eq_right zero,ite_eq_right zero]
  by_cases one : a = 1
  · rw [ite_eq_left one,ite_eq_left one]; rfl
  rw [ite_eq_right one,ite_eq_right one]
  by_cases minus : a = -1
  · rw [ite_eq_left minus,ite_eq_left minus]; rfl
  rw [ite_eq_right minus,ite_eq_right minus]
  by_cases fits : (a.natAbs.log2+1)*b.toNat ≤ 8192
  · rw [ite_eq_left fits,decide_eq_true fits]; rfl
  · rw [ite_eq_right fits,decide_eq_false fits]; rfl

def observe (p : Comma.Result × BinaryScript.World) : Reply × BinaryScript.World :=
  (reply p.1,p.2)

def Numeric (p : BinaryScript.Expr) : Prop :=
  ∀ h v t, BinaryScript.evaluate true p h = some (.ok v,t) → Scalar v

theorem numeric_literal (s : Scalar x) : Numeric (.literal x) := by
  intro h v t eq
  rw [BinaryScript.evaluate] at eq
  cases eq
  exact s

end JsProof.JSCert.FlowBridge.Exponent

namespace JsProof.JSCert.FlowBridge.Arithmetic
open JsProof.Flow JsProof.Test262 Comma Exponent
open SourceConversion (Operator)

variable {sys : Machine} {view : View} {m : Module} {x y : Val}
  {op : Binary} {code : Objects.Compound.Binary}

theorem integer (pair : Operator op code) (a b : Int) :
    (BinaryScript.Big.run code a b).map Exponent.result = primitiveBinary op (big a) (big b) := by
  cases pair with
  | exp => exact Exponent.integers a b
  | div =>
    by_cases hz : b = 0
    · subst b; rfl
    rw [BinaryScript.Big.run,ite_eq_right hz]
    exact (div_big a b hz).symm
  | rem =>
    by_cases hz : b = 0
    · subst b; rfl
    rw [BinaryScript.Big.run,ite_eq_right hz]
    exact (rem_big a b hz).symm
  | shl =>
    rw [BinaryScript.Big.run]
    change (BinaryScript.Big.shift a b >>= fun v => some (.ok v)).map Exponent.result =
      (BinaryScript.Big.shift a b).map _
    cases BinaryScript.Big.shift a b <;> rfl
  | shr =>
    rw [BinaryScript.Big.run]
    change (BinaryScript.Big.shift a (-b) >>= fun v => some (.ok v)).map Exponent.result =
      (BinaryScript.Big.shift a (-b)).map _
    cases BinaryScript.Big.shift a (-b) <;> rfl
  | _ => rfl

theorem real (pair : Operator op code) (a b : Values.Number) :
    primitiveBinary op (number a) (number b) =
      (Compound.ArithmeticNumber.run a b code).map (fun n => .ok (number n)) := by
  rw [← Registered.Numbers.binary]
  cases pair <;> rfl

theorem converted (code : Objects.Compound.Binary) (h : BinaryScript.World) (sc : Scalar x) :
    BinaryScript.converted code h x = BinaryScript.done h x := by
  cases code <;> cases sc <;> rfl

theorem real_calculation (code : Objects.Compound.Binary) (h : BinaryScript.World)
    (z w : Values.Number) : BinaryScript.primitive code h (number z) (number w) =
    BinaryScript.lift (((Compound.ArithmeticNumber.run z w code) >>= fun n =>
      some (Objects.Completion.normal (number n))).map fun c => (c,h)) := by
  have apply_compute : BinaryScript.primitive code h (number z) (number w) =
      BinaryScript.lift ((Compound.compute code (number z) (number w)).map fun c => (c,h)) := by
    cases code <;> rfl
  have compute : Compound.compute code (number z) (number w) =
      Compound.numericOperands code (number z) (number w) := by
    by_cases add : code = .add
    · cases add; rfl
    rw [Compound.compute.eq_def,ite_eq_right add]
  rw [apply_compute,compute]
  rfl

theorem calculation (pair : Operator op code) (h : BinaryScript.World)
    (a : Scalar x) (b : Scalar y) :
    (BinaryScript.calculate code h x y).map Exponent.observe =
      (primitiveBinary op x y).map (fun out => (out,h)) := by
  rw [BinaryScript.calculate,converted _ _ a]
  change (BinaryScript.forward (BinaryScript.converted code h y)
    (fun v t => BinaryScript.primitive code t x v)).map _ = _
  rw [converted _ _ b]
  change (BinaryScript.primitive code h x y).map _ = _
  cases a with
  | int z =>
    cases b with
    | real => cases pair <;> rfl
    | int w =>
      rw [← integer pair]
      have eq : BinaryScript.primitive code h (big z) (big w) =
          (BinaryScript.Big.run code z w).map (fun r => (r.map big,h)) := by
        cases code <;> rfl
      rw [eq]
      cases BinaryScript.Big.run code z w <;> rfl
  | real z =>
    cases b with
    | int => cases pair <;> rfl
    | real w =>
      rw [real pair]
      rw [real_calculation]
      cases Compound.ArithmeticNumber.run z w code <;> rfl

theorem operand (pair : Operator op code) (a : Scalar x) : SourceConversion.operands m op x = Act.pure x := by
  cases pair <;> cases a <;> rfl

theorem source (pair : Operator op code) {s t : World} {r : Reply} (a : Scalar x) (b : Scalar y) :
    Runs sys (SourceConversion.binaryOp m op x y) s r t ↔
      primitiveBinary op x y = some r ∧ s = t := by
  rw [SourceConversion.binaryOp]
  cases eq : primitiveBinary op x y with
  | some out => exact Runs.done_iff.trans (and_congr (Option.some.injEq _ _).symm.to_iff Iff.rfl)
  | none =>
    rw [operand pair a,operand pair b]
    change Runs sys (Act.lift "binary conversion" (primitiveBinary op x y)) s r t ↔ _
    rw [eq,Act.lift]
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨eq,_⟩
      cases eq

theorem same (pair : Operator op code) (a : Scalar x) (b : Scalar y) :
    Same sys view (SourceConversion.binaryOp m op x y) (fun h =>
      BinaryScript.calculate code h x y) := by
  intro s r h
  dsimp only
  have relation := calculation pair (view s) a b
  constructor
  · rintro ⟨_,run,rfl⟩
    obtain ⟨out,rfl⟩ := (source pair a b).mp run
    rw [out,Option.map_some] at relation
    obtain ⟨⟨c,_⟩,calcOK,eq⟩ := Objects.Assign.map_some relation
    obtain ⟨resultEq,rfl⟩ := Prod.mk.inj eq
    exact ⟨c,calcOK,resultEq⟩
  · rintro ⟨c,calcOK,rfl⟩
    rw [calcOK,Option.map_some] at relation
    obtain ⟨r,computed,eq⟩ := Objects.Assign.map_some relation.symm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨s,(source pair a b).mpr ⟨computed,rfl⟩,rfl⟩

variable {a b : Flow.Expr} {p q : BinaryScript.Expr}

/-- Expressions may throw or perform arbitrary matching effects.
Only their successful returns enter the numeric rule. -/
theorem expression (pair : Operator op code)
    (left : Matches sys view m a p) (right : Matches sys view m b q)
    (base : Numeric p) (exponent : Numeric q) :
    Matches sys view m (.binary op a b) (.binary (.numeric code) p q) := by
  have stage (v : Val) (sc : Scalar v) :
      Same sys view (combine m op v (eval m b))
        (fun h => BinaryScript.forward (BinaryScript.evaluate true q h)
          (fun w j => BinaryScript.calculate code j v w)) := by
    rw [combine,pair.eager v]
    refine forward_on_results (k := SourceConversion.binaryOp m op v)
      (g := fun w j => BinaryScript.calculate code j v w) right ?_
    rintro w ⟨_,_,ran⟩
    exact same pair sc (exponent _ _ _ ran)
  have agreement := forward_on_results (k := fun v => combine m op v (eval m b))
    (g := fun v h => BinaryScript.forward (BinaryScript.evaluate true q h)
      (fun w j => BinaryScript.calculate code j v w)) left
    (fun v ⟨_,_,ok⟩ => stage v (base _ _ _ ok))
  intro s r h
  have bind (t : World) : Runs sys (eval m (.binary op a b)) s r t ↔
      Runs sys (Act.bind (eval m a) (fun v => combine m op v (eval m b))) s r t := by
    rw [eval,evaluate,Runs.force_bind_iff]
    exact Iff.rfl
  refine (exists_congr (fun t => and_congr (bind t) Iff.rfl)).trans ?_
  rw [BinaryScript.evaluate]
  exact agreement s r h

theorem result_scalar (pair : Operator op code) {v : Val} (a : Scalar x) (b : Scalar y)
    (ok : primitiveBinary op x y = some (.ok v)) : Scalar v := by
  cases a with
  | int z =>
    cases b with
    | real u => rw [(Bitwise.mixed pair z u).1] at ok; cases ok
    | int w =>
      rw [← integer pair] at ok
      obtain ⟨r,_,eq⟩ := Objects.Assign.map_some ok
      cases r <;> cases eq
      exact .int _
  | real u =>
    cases b with
    | int z => rw [(Bitwise.mixed pair z u).2] at ok; cases ok
    | real w =>
      rw [real pair] at ok
      obtain ⟨n,_,eq⟩ := Objects.Assign.map_some ok
      cases eq
      exact .real _

theorem numeric (pair : Operator op code) (base : Numeric p) (exponent : Numeric q) :
    Numeric (.binary (.numeric code) p q) := by
  intro h v t ok
  obtain ⟨_,_,_,w,one,two,ran⟩ := BinaryScript.arithmetic_operands ok
  have l := base _ _ _ one
  have r := exponent _ _ _ two
  have rel := calculation pair w l r
  rw [BinaryScript.calculate_iff.mpr ran,Option.map_some] at rel
  obtain ⟨_,computed,eq⟩ := Objects.Assign.map_some rel.symm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact result_scalar pair l r computed

/-- A successful result can participate in the next arithmetic node.
An exceptional result still has to preserve the visible final world. -/
theorem compose (pair : Operator op code) (left : Matches sys view m a p ∧ Numeric p)
    (right : Matches sys view m b q ∧ Numeric q) :
    Matches sys view m (.binary op a b) (.binary (.numeric code) p q) ∧
      Numeric (.binary (.numeric code) p q) :=
  ⟨expression pair left.1 right.1 left.2 right.2,numeric pair left.2 right.2⟩

end JsProof.JSCert.FlowBridge.Arithmetic
