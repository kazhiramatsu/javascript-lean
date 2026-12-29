import Test262BufferConversionsRows

/-!
A single transition through the actual numeric coercion methods underlies both length transfer and each slice endpoint. A padded string is accepted only when it produces the same Number as the raw argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferConversions
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

inductive Arg where
  | input (form : Form) (value : Objects.Value)
  | thrower

def Arg.number (side : Side) (s : Trace) : Arg → Option (Objects.Completion Number × Trace)
  | .input f raw => (numeric f side raw s).map (fun a => (a.1,a.2.extra))
  | .thrower =>
    (Strings.toNumber throwing (Form.value.heap s) (.object 0)).map (fun a => (a.1,a.2.extra))

/-- Identity 5 is the thrown CustomError. Identity 6 represents a fresh
intrinsic TypeError observed only by same-realm constructor identity. -/
def typeErr : Fault := .raised (.object 6)
def customErr : Fault := .raised (.object 5)

def asLength : Objects.Completion Number → Except Fault Nat
  | .normal v =>
    match DataViews.toIndex v with
    | .ok k => .ok k
    | .error _ => .error .range
  | .typeError => .error typeErr
  | .throwValue e => .error (.raised e)

def asBound : Objects.Completion Number → Except Fault (Option Number)
  | .normal v => .ok (some v)
  | .typeError => .error typeErr
  | .throwValue e => .error (.raised e)

def Arg.convert (x : Arg) : Convert Trace := fun b s => do
  let (v,t) ← x.number .length s
  return (asLength v,b,t)

def Arg.hook (side : Side) (x : Arg) : Window.Hook Trace := fun b s => do
  let (v,t) ← x.number side s
  return (asBound v,b,t)

inductive Uses (a : Resolved) : Arg → Form → Prop where
  | raw (f : Form) : Uses a (.input f (.primitive a.raw)) f
  | padded : a.padded = some t → Uses a (.input .direct (.primitive (.text t))) .direct

theorem ResolvedBy.obtained (cert : ResolvedBy family r a) (used : Uses a x f)
    (side : Side) (s : Trace) : x.number side s = some (.normal a.value,f.after side s) := by
  cases used with
  | raw f =>
    rw [Arg.number,converted f side s _ rfl cert.numeric]
    rfl
  | padded yes =>
    rw [Arg.number,converted .direct side s _ rfl (cert.padded_text yes).2]
    rfl

theorem ResolvedBy.read_bound (cert : ResolvedBy family r a) (used : Uses a x f)
    (side : Side) (b : Buffer) (s : Trace) :
    x.hook side b s = some (.ok (some a.value),b,f.after side s) := by
  rw [Arg.hook,cert.obtained used]
  rfl

theorem ResolvedBy.read_length (cert : ResolvedBy .transfer r a) (used : Uses a x f)
    (b : Buffer) (s : Trace) :
    x.convert b s = some (.ok r.expected.toNat,b,f.after .length s) := by
  rw [Arg.convert,cert.obtained used]
  change some (asLength (.normal a.value),_,_) = _
  rw [asLength,cert.transfers.2.2]

theorem ResolvedBy.moved (cert : ResolvedBy .transfer r a) (used : Uses a x f)
    (initial : Trace) :
    transfer .immutable (Lock.receiver 8 none) x.convert initial =
      some (frozen none r.expected.toNat,f.after .length initial) := by
  have bound : r.expected.toNat ≤ 255 := by
    apply Int.ofNat_le.mp
    rw [Int.toNat_of_nonneg cert.transfers.1]
    exact cert.transfers.2.1
  exact transfer_iff.mpr (.normal (.length rfl rfl) (cert.read_length used _ _)
    (freeze_commit 8 none (Nat.le_trans bound (by decide))))

theorem ResolvedBy.moved_all (cert : ResolvedBy .transfer r a) :
    ∀ x f, Uses a x f →
    transfer .immutable (Lock.receiver 8 none) x.convert [] =
      some (frozen none r.expected.toNat,f.after .length []) :=
  fun _ _ u => cert.moved u []

end JsProof.Test262.BufferConversions
