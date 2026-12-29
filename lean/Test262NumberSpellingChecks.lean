import Test262NumberSpellingText
import Test262NumberSurfaceConstants

/-!
Number on strings and unary plus share StringToNumber. Evaluate both assertion arguments and the third argument's possible extra conversion before SameValue. The only nonconstant diagnostic expression appends the exact NaN spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberSpelling
open JsProof.Values JsProof.Objects

inductive Form where | call | plus
  deriving Repr, Lean.ToExpr

structure Invocation where
  form : Form
  arg : Argument
  deriving Repr, Lean.ToExpr

def Invocation.result (q : Invocation) (helper : Bool) :=
  (q.arg.spell helper).bind number

inductive Entered : Form → Text → Number → Prop where
  | call : codec.asNumber (.primitive (.text s)) = some (.normal x) → Entered .call s x
  | plus : codec.asNumber (.primitive (.text s)) = some (.normal x) → Entered .plus s x

theorem Entered.frame (yes : Entered form s x) (ops : Strings.Ops S) (h : Heap S)
    (ok : ops.codec = codec) :
    Strings.toNumber ops h (.primitive (.text s)) = some (.normal x,h) := by
  apply Strings.coerce_iff.mpr
  cases yes with
  | call value | plus value =>
    rw [ok]
    exact .value (x:=.primitive (.text s)) (Conversion.Exotic.run_iff.mp rfl) value

def Applied (helper : Bool) (q : Invocation) (x : Number) :=
  ∃ s, Spelled helper q.arg s ∧ Converts s x ∧ Entered q.form s x

theorem applied_iff : q.result helper = some x ↔ Applied helper q x := by
  constructor
  · intro done
    obtain ⟨s,first,second⟩ := Assign.bind_some_iff.mp done
    have conv := number_iff.mp second
    refine ⟨s,spell_iff.mp first,conv,?_⟩
    cases q.form with
    | call => exact .call (to_number conv)
    | plus => exact .plus (to_number conv)
  · rintro ⟨_,built,conv,_⟩
    rw [Invocation.result,spell_iff.mpr built]
    exact number_iff.mpr conv

inductive Expected where
  | decimal (negative : Bool) (coefficient : Nat) (exp : Int)
  | infinity (negative : Bool)
  | nan
  | property (name : NumberSurface.Constant)
  | invoke (q : Invocation)
  deriving Repr, Lean.ToExpr

def Expected.result (helper : Bool) : Expected → Option Number
  | .decimal sign c e => fromParts sign c e
  | .infinity neg => some (exceptional neg)
  | .nan => some .nan
  | .property k => some k.value
  | .invoke q => q.result helper

def Expects (helper : Bool) : Expected → Number → Prop
  | .decimal sign c e,x => c < 10^20 ∧
    Decimal.Rounded sign (Decimal.parts c e).1 (Decimal.parts c e).2 x
  | .infinity neg,x => exceptional neg = x
  | .nan,x => Number.nan = x
  | .property k,x => k.value = x
  | .invoke q,x => Applied helper q x

theorem expected_iff {rhs : Expected} :
    rhs.result helper = some x ↔ Expects helper rhs x := by
  cases rhs with
  | decimal => exact fromParts_iff
  | infinity | nan | property => exact Option.some.injEq _ _ |>.to_iff
  | invoke => exact applied_iff

def nanText : Text := [78,97,78]

theorem nan_text : codec.asText (.primitive (.number .nan)) = some (.normal nanText) := by rfl

inductive Message where
  | plain
  | append (msg : Text) (rhs : Invocation)
  deriving Repr, Lean.ToExpr

def Message.valid (helper : Bool) : Message → Bool
  | .plain => true
  | .append msg q => Strings.allowed msg &&
    decide (q.result helper = some .nan) && Strings.allowed (msg ++ nanText)

inductive Finished (helper : Bool) : Message → Prop where
  | plain : Finished helper .plain
  | append : msg.Representable → Applied helper q .nan →
      codec.asText (.primitive (.number .nan)) = some (.normal nanText) →
      (msg ++ nanText).Representable → Finished helper (.append msg q)

theorem message_iff {note : Message} : note.valid helper = true ↔ Finished helper note := by
  constructor
  · intro ok
    cases note with
    | plain => exact .plain
    | append msg q =>
      simp only [Message.valid,Bool.and_eq_true,Strings.allowed_iff,decide_eq_true_eq,
        applied_iff] at ok
      exact .append ok.1.1 ok.1.2 nan_text ok.2
  · intro done
    cases done with
    | plain => rfl
    | append good converted _ out =>
      simp only [Message.valid,Bool.and_eq_true,Strings.allowed_iff,decide_eq_true_eq,
        applied_iff]
      exact ⟨⟨good,converted⟩,out⟩

structure Check where
  actual : Invocation
  expected : Expected
  note : Message
  deriving Repr, Lean.ToExpr

def Check.passes (q : Check) (helper : Bool) : Bool :=
  match q.actual.result helper, q.expected.result helper with
  | some x,some y => x.sameValue y && q.note.valid helper
  | _,_ => false

def Observed (helper : Bool) (q : Check) :=
  ∃ x y, Applied helper q.actual x ∧ Expects helper q.expected y ∧
    Finished helper q.note ∧ x.sameValue y = true

theorem observed_iff {q : Check} : q.passes helper = true ↔ Observed helper q := by
  constructor
  · intro ok
    rw [Check.passes] at ok
    cases a : q.actual.result helper with
    | none => rw [a] at ok;cases ok
    | some x =>
      cases b : q.expected.result helper with
      | none => rw [a,b] at ok;cases ok
      | some y =>
        rw [a,b] at ok
        have both := Bool.and_eq_true _ _ |>.mp ok
        exact ⟨x,y,applied_iff.mp a,expected_iff.mp b,message_iff.mp both.2,both.1⟩
  · rintro ⟨_,_,a,b,note,eq⟩
    rw [Check.passes,applied_iff.mpr a,expected_iff.mpr b]
    exact Bool.and_eq_true _ _ |>.mpr ⟨eq,message_iff.mpr note⟩

theorem Observed.output (done : Observed helper q) :
    ∃ x, Applied helper q.actual x ∧ Expects helper q.expected x ∧ Finished helper q.note := by
  obtain ⟨x,y,a,b,ok,eq⟩ := done
  cases (Number.sameValue_iff _ _).mp eq
  exact ⟨x,a,b,ok⟩

structure Program where
  helper : Bool
  checks : List Check
  deriving Repr, Lean.ToExpr

def approved (p : Program) := p.checks.all (fun q => q.passes p.helper)
def Runs (p : Program) := ∀ q ∈ p.checks, Observed p.helper q

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,checked_all]
  exact ⟨fun all q mem => observed_iff.mp (all q mem),
    fun all q mem => observed_iff.mpr (all q mem)⟩

end JsProof.Test262.NumberSpelling
