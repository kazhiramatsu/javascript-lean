import Test262ThrowValueExpr

/-!
The throw operand is evaluated before entering catch. The fresh catch name receives precisely the thrown payload. It is unavailable outside the handler. A failed guard throws the harness error. A successful marker assignment is followed by its separate outer assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowValue
open JsProof.Values (Datum Number)
open GeneratorMeta (unpack repack guarded)

inductive Comparison where
  | strict
  | same
  deriving Lean.ToExpr

def Comparison.test : Comparison → Datum → Datum → Bool
  | .strict => Harness.strict
  | .same => Harness.same

def Comparison.holds : Comparison → Datum → Datum → Prop
  | .strict,x,y => Harness.strict x y = true
  | .same,x,y => x = y

theorem comparison_iff : Comparison.test kind x y = true ↔ Comparison.holds kind x y := by
  cases kind with
  | strict => rfl
  | same => exact Harness.same_iff ..

theorem signed_zero :
    Comparison.test .strict (.number Number.negZero) (.number Number.posZero) = true ∧
    Comparison.test .same (.number Number.negZero) (.number Number.posZero) = false :=
  ⟨rfl,rfl⟩

theorem nan :
    Comparison.test .strict (.number .nan) (.number .nan) = false ∧
    Comparison.test .same (.number .nan) (.number .nan) = true :=
  ⟨rfl,rfl⟩

structure Trial where
  thrown : Expr
  expected : Expr
  comparison : Comparison
  mark : Option (Datum × Datum) := none
  deriving Lean.ToExpr

inductive Payload where
  | data (x : Datum)
  | failure

def undef := Payload.data .undef

def Trial.after (t : Trial) (s : Store) : Store :=
  match t.mark with
  | none => s
  | some (assigned,_) => s.set .flag assigned

def Trial.value (t : Trial) : Payload :=
  match t.mark with
  | none => undef
  | some (assigned,_) => .data assigned

def Trial.handler (t : Trial) : TryFlow.Handler Store Payload
  | .failure,s => some (.thrown .failure,s)
  | .data x,s => do
    let y ← eval s t.expected
    if t.comparison.test x y then pure (.normal (some t.value),t.after s)
    else pure (.thrown .failure,s)

def Trial.final (t : Trial) (s : Store) : Bool :=
  match t.mark with
  | none => true
  | some (_,expected) =>
    match s.get .flag with
    | some v => Harness.same v expected
    | none => false

def Trial.Ends (t : Trial) (s : Store) : Prop :=
  match t.mark with
  | none => True
  | some (_,expected) => s.get .flag = some expected

theorem final_iff : Trial.final t s = true ↔ Trial.Ends t s := by
  unfold Trial.final Trial.Ends
  cases t.mark with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some pair =>
    cases pair with
    | mk a b =>
      cases s.get .flag with
      | none => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
      | some v => exact (Harness.same_iff ..).trans ⟨congrArg some,Option.some.inj⟩

def Trial.accept (t : Trial) (s : Store) : Option Store := do
  let x ← eval s t.thrown
  let y ← eval s t.expected
  guard (t.comparison.test x y)
  let u := t.after s
  guard (t.final u)
  pure u

structure Caught (t : Trial) (s u : Store) : Prop where
  delivered : ∃ x y, Evaluated s t.thrown x ∧ Evaluated s t.expected y ∧
    t.comparison.holds x y ∧ TryFlow.Execution undef (TryFlow.raise (.data x))
      (some t.handler) none s (.normal (some t.value),u)
  writes : u = t.after s
  result : t.Ends u

theorem trial_iff : Trial.accept t s = some u ↔ Caught t s u := by
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := unpack h
    obtain ⟨y,hy,h⟩ := unpack h
    obtain ⟨_,ok,h⟩ := unpack h
    obtain ⟨_,post,h⟩ := unpack h
    cases h
    have agree := guarded ok
    have ran : t.handler (.data x) s = some (.normal (some t.value),t.after s) := by
      rw [Trial.handler]
      refine repack hy ?_
      rw [agree];rfl
    exact ⟨⟨x,y,evaluated hx,evaluated hy,comparison_iff.mp agree,
      TryFlow.caught (x := .data x) (e := .normal (some t.value)) rfl ran⟩,
      rfl,final_iff.mp (guarded post)⟩
  · rintro ⟨⟨_,_,hx,hy,ok,_⟩,rfl,last⟩
    have agree := comparison_iff.mpr ok
    have final := final_iff.mpr last
    rw [Trial.accept]
    refine repack hx.known ?_
    refine repack hy.known ?_
    rw [agree]
    change (do guard (t.final (t.after s)); pure (t.after s)) = some _
    rw [final];rfl

theorem unchanged {t : Trial} {s u} (known : Caught t s u) (plain : t.mark = none) : u = s := by
  rw [known.writes,Trial.after,plain]

end JsProof.Test262.ThrowValue
