import Test262BufferConversionsMatrix
import Test262Reflexivity

/-!
Distinguish RangeError from TypeError and a constructor-local throw. Failed transfers never detach. Failure of the first slice endpoint suppresses the second argument conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferConversions
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

/-- Primitive bad values. The two symbols are fresh and registry identities. -/
inductive Invalid where
  | fresh | global | bigint
  deriving Repr, DecidableEq, Lean.ToExpr

def Invalid.raw : Invalid → Objects.Value
  | .fresh => .symbol 1
  | .global => .symbol 2
  | .bigint => .primitive (.big 1)

inductive Outside where
  | negative | limit | positiveInfinity | negativeInfinity
  deriving Repr, DecidableEq, Lean.ToExpr

def Outside.number : Outside → Number
  | .negative => (Number.ofNat 1).negate
  | .limit => .ofNat (2^53)
  | .positiveInfinity => .posInfinity
  | .negativeInfinity => .negInfinity

def Outside.text : Outside → Text
  | .negative => GeneratorMeta.ascii "-1"
  | .limit => GeneratorMeta.ascii "9007199254740992"
  | .positiveInfinity => GeneratorMeta.ascii "Infinity"
  | .negativeInfinity => GeneratorMeta.ascii "-Infinity"

theorem Outside.beyond (bad : Outside) :
    NumberText.render bad.number = some bad.text ∧
    NumericText.toNumber (surround bad.text) = some bad.number ∧
    asLength (.normal bad.number) = .error .range := by
  cases bad <;> refine ⟨?_,?_,?_⟩ <;> kernel_rfl

/-- The whole family of rejection inputs for the three loops in the
transfer case and the two final object failures common to both cases. -/
inductive Rejects : Arg → Form → Fault → Prop where
  | primitive (bad : Invalid) (f : Form) : Rejects (.input f bad.raw) f typeErr
  | exhausted (f : Form) : f = .fallback ∨ f = .exotic →
    Rejects (.input f (.object 4)) f typeErr
  | thrown : Rejects .thrower .direct customErr

theorem Rejects.result {x f e} (bad : Rejects x f e) (side : Side) (s : Trace) :
    ∃ r, x.number side s = some (r,f.after side s) ∧
      asBound r = .error e ∧ asLength r = .error e := by
  cases bad with
  | primitive bad f =>
    have primitive : Conversion.candidate bad.raw = some bad.raw := by cases bad <;> rfl
    have miss : codec.asNumber bad.raw = some .typeError := by cases bad <;> rfl
    refine ⟨.typeError,?_,rfl,rfl⟩
    rw [Arg.number,converted f side s bad.raw primitive miss]
    rfl
  | exhausted f ok =>
    refine ⟨.typeError,?_,rfl,rfl⟩
    rw [Arg.number,BufferConversions.exhausted f side s ok]
    rfl
  | thrown =>
    refine ⟨.throwValue (.object 5),?_,rfl,rfl⟩
    rw [Arg.number,(BufferConversions.thrown s).1]
    rfl

theorem Rejects.hook {x f e} (bad : Rejects x f e) (side : Side) (s : Trace) (b : Buffer) :
    x.hook side b s = some (.error e,b,f.after side s) := by
  obtain ⟨v,read,hit,_⟩ := bad.result side s
  rw [Arg.hook,read]
  exact congrArg (fun r => some (r,b,f.after side s)) hit

inductive RejectedLength : Arg → Form → Fault → Prop where
  | invalid : Rejects x f e → RejectedLength x f e
  | range (bad : Outside) (f : Form) :
    RejectedLength (.input f (.primitive (.number bad.number))) f .range
  | text (bad : Outside) :
    RejectedLength (.input .direct (.primitive (.text (surround bad.text)))) .direct .range

theorem RejectedLength.result (bad : RejectedLength x f e) :
    ∃ r, x.number .length [] = some (r,f.after .length []) ∧ asLength r = .error e := by
  cases bad with
  | invalid miss =>
    obtain ⟨v,read,_,why⟩ := miss.result .length []
    exact ⟨v,read,why⟩
  | range out =>
    refine ⟨.normal out.number,?_,out.beyond.2.2⟩
    rw [Arg.number,converted f .length [] (.primitive (.number out.number)) rfl
      (show codec.asNumber (.primitive (.number out.number)) = some (.normal out.number) from rfl)]
    rfl
  | text out =>
    have num : codec.asNumber (.primitive (.text (surround out.text))) =
        some (.normal out.number) := by
      change (NumericText.toNumber _).map _ = _
      rw [out.beyond.2.1]
      rfl
    refine ⟨.normal out.number,?_,out.beyond.2.2⟩
    rw [Arg.number,converted .direct .length [] _ rfl num]
    rfl

theorem RejectedLength.abrupt (bad : RejectedLength x f e) :
    transfer .immutable (Lock.receiver 8 none) x.convert [] =
      some (⟨Lock.receiver 8 none,.error e⟩,f.after .length []) := by
  obtain ⟨v,read,why⟩ := bad.result
  apply abrupt_first _ _ _ _ rfl
  rw [Arg.convert,read]
  exact congrArg (fun r => some (r,Lock.receiver 8 none,f.after .length [])) why

theorem Rejects.low (bad : Rejects x f e) (other : Window.Hook Trace) :
    Window.slice (Lock.receiver 32 none) (x.hook .bad) other [] =
      some (.error e,Lock.receiver 32 none,f.after .bad []) :=
  Window.slice_iff.mpr (.low (.bounds rfl) (bad.hook _ _ _))

theorem Rejects.high (bad : Rejects x f e) (cert : ResolvedBy .slice r a) :
    let y := Arg.input .value (.primitive a.raw)
    Window.slice (Lock.receiver 32 none) (y.hook .good) (x.hook .bad) [] =
      some (.error e,Lock.receiver 32 none,f.after .bad (Form.value.after .good [])) :=
  Window.slice_iff.mpr (.high (.bounds rfl) (cert.read_bound (.raw .value) _ _ _)
    (bad.hook _ _ _))

end JsProof.Test262.BufferConversions
