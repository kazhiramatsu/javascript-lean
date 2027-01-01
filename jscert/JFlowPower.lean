import JFlowComma

/-!
Exponentiation after effectful operand evaluation. A successful operand
must be a Number or BigInt. Its expression may still have visible effects
or throw. Both interpreters use the same budget and Number boundary.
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

theorem arithmetic (h : BinaryScript.World) (a : Scalar x) (b : Scalar y) :
    (BinaryScript.calculate .exp h x y).map observe =
      (primitiveBinary .exp x y).map (fun out => (out,h)) := by
  cases a with
  | int z =>
    cases b with
    | real n => rfl
    | int w =>
      change ((BinaryScript.Big.run .exp z w).map
        (fun r => (r.map big,h))).map observe = (powerBig z w).map _
      rw [← integers]
      cases BinaryScript.Big.run .exp z w <;> rfl
  | real z =>
    cases b with
    | int w => rfl
    | real w =>
      rw [Flow.Power.numeric]
      change (BinaryScript.lift (((NumberExponent.run z w) >>= fun n =>
        some (Objects.Completion.normal (number n))).map fun c => (c,h))).map observe = _
      cases NumberExponent.run z w <;> rfl

theorem operand (a : Scalar x) : SourceConversion.operands m .exp x = Act.pure x := by
  cases a <;> rfl

theorem source {s t : World} {r : Reply} (a : Scalar x) (b : Scalar y) :
    Runs sys (SourceConversion.binaryOp m .exp x y) s r t ↔
      primitiveBinary .exp x y = some r ∧ s = t := by
  rw [SourceConversion.binaryOp]
  cases eq : primitiveBinary .exp x y with
  | some out => exact Runs.done_iff.trans (and_congr (Option.some.injEq _ _).symm.to_iff Iff.rfl)
  | none =>
    rw [operand a,operand b]
    change Runs sys (Act.lift "binary conversion" (primitiveBinary .exp x y)) s r t ↔ _
    rw [eq,Act.lift]
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨eq,_⟩
      cases eq

theorem same (a : Scalar x) (b : Scalar y) :
    Same sys view (SourceConversion.binaryOp m .exp x y) (fun h =>
      BinaryScript.calculate .exp h x y) := by
  intro s r h
  dsimp only
  have relation := arithmetic (view s) a b
  constructor
  · rintro ⟨_,run,rfl⟩
    obtain ⟨out,rfl⟩ := (source a b).mp run
    rw [out,Option.map_some] at relation
    obtain ⟨⟨c,_⟩,calcOK,eq⟩ := Objects.Assign.map_some relation
    obtain ⟨resultEq,rfl⟩ := Prod.mk.inj eq
    exact ⟨c,calcOK,resultEq⟩
  · rintro ⟨c,calcOK,rfl⟩
    rw [calcOK,Option.map_some] at relation
    obtain ⟨r,computed,eq⟩ := Objects.Assign.map_some relation.symm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨s,(source a b).mpr ⟨computed,rfl⟩,rfl⟩


variable {a b : Flow.Expr} {p q : BinaryScript.Expr}

def Numeric (p : BinaryScript.Expr) : Prop :=
  ∀ h v t, BinaryScript.evaluate true p h = some (.ok v,t) → Scalar v

theorem numeric_literal (s : Scalar x) : Numeric (.literal x) := by
  intro h v t eq
  rw [BinaryScript.evaluate] at eq
  cases eq
  exact s

/-- Expressions may throw or perform arbitrary matching effects.
Only their successful returns enter the numeric rule. -/
theorem power (left : Matches sys view m a p) (right : Matches sys view m b q)
    (base : Numeric p) (exponent : Numeric q) :
    Matches sys view m (.binary .exp a b) (.binary (.numeric .exp) p q) := by
  have stage (v : Val) (sc : Scalar v) :
      Same sys view (combine m .exp v (eval m b))
        (fun h => BinaryScript.forward (BinaryScript.evaluate true q h)
          (fun w j => BinaryScript.calculate .exp j v w)) := by
    refine forward_on_results (k := SourceConversion.binaryOp m .exp v)
      (g := fun w j => BinaryScript.calculate .exp j v w) right ?_
    rintro w ⟨_,_,ran⟩
    exact same sc (exponent _ _ _ ran)
  have agreement := forward_on_results (k := fun v => combine m .exp v (eval m b))
    (g := fun v h => BinaryScript.forward (BinaryScript.evaluate true q h)
      (fun w j => BinaryScript.calculate .exp j v w)) left
    (fun v ⟨_,_,ok⟩ => stage v (base _ _ _ ok))
  intro s r h
  have bind (t : World) : Runs sys (eval m (.binary .exp a b)) s r t ↔
      Runs sys (Act.bind (eval m a) (fun v => combine m .exp v (eval m b))) s r t := by
    rw [eval,evaluate,Runs.force_bind_iff]
    exact Iff.rfl
  refine (exists_congr (fun t => and_congr (bind t) Iff.rfl)).trans ?_
  rw [BinaryScript.evaluate]
  exact agreement s r h


theorem result_scalar {v : Val} (a : Scalar x) (b : Scalar y)
    (ok : primitiveBinary .exp x y = some (.ok v)) : Scalar v := by
  cases a with
  | int z =>
    cases b with
    | real => cases ok
    | int n =>
      by_cases neg : n < 0
      · rw [Power.negative z neg] at ok
        cases ok
      · change powerBig z n = _ at ok
        rw [powerBig,ite_eq_right neg] at ok
        split at ok <;> repeat' first | split at ok | cases ok <;> exact .int _
  | real u =>
    cases b with
    | int => cases ok
    | real w =>
      rw [Power.numeric] at ok
      cases eq : NumberExponent.run u w <;> rw [eq] at ok <;> cases ok
      exact .real _

theorem Numeric.power (base : Numeric p) (exponent : Numeric q) :
    Numeric (.binary (.numeric .exp) p q) := by
  intro h v t ok
  obtain ⟨_,_,_,w,one,two,ran⟩ := BinaryScript.arithmetic_operands ok
  have l := base _ _ _ one
  have r := exponent _ _ _ two
  have rel := arithmetic w l r
  rw [BinaryScript.calculate_iff.mpr ran,Option.map_some] at rel
  obtain ⟨_,computed,eq⟩ := Objects.Assign.map_some rel.symm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact result_scalar l r computed

/-- The compound result can be used directly as either operand of
another power, retaining both the state correspondence and the sort. -/
theorem compose (left : Matches sys view m a p ∧ Numeric p)
    (right : Matches sys view m b q ∧ Numeric q) :
    Matches sys view m (.binary .exp a b) (.binary (.numeric .exp) p q) ∧
      Numeric (.binary (.numeric .exp) p q) :=
  ⟨power left.1 right.1 left.2 right.2,left.2.power right.2⟩


end JsProof.JSCert.FlowBridge.Exponent
