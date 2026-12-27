import Test262TypedArrayResizeBody

/-! One try/catch followed by a call. A failed resize retains its
predecessor extent, including any successful earlier changes.
Every byte observation uses the resulting extent. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayResize
open Objects TypedArrays DataViews TypedArrayStates TypedArraySetup

def Step.valid (step : Step) := step.request.valid && step.method.supported

structure Event where
  success : Bool
  extent : Extent
  outcome : Outcome
  deriving Repr, Lean.ToExpr, DecidableEq

def dispatch (s : Setup) (k : Element) (b : Extent) (step : Step) (resources : Bool) : Event :=
  let change := resize b k step.request resources
  ⟨change.1,change.2,applied s k change.2.bytes step.method⟩

structure Occurs (s : Setup) (k : Element) (b : Extent) (step : Step)
    (resources : Bool) (e : Event) : Prop where
  index : toIndex (step.request.numeric k) = step.request.index k
  change : resize b k step.request resources = (e.success,e.extent)
  method : Application s k e.extent.bytes step.method e.outcome

variable {s : Setup} {k : Element} {b : Extent} {step : Step} {resources : Bool} {e : Event}

theorem dispatch_iff (ok : step.valid = true) :
    dispatch s k b step resources = e ↔ Occurs s k b step resources e := by
  obtain ⟨small,allowed⟩ := (Bool.and_eq_true _ _).mp ok
  constructor
  · intro same
    cases same
    exact ⟨exact_index small _,rfl,(applied_iff allowed).mp rfl⟩
  · intro done
    rw [dispatch,done.change]
    dsimp only
    rw [(applied_iff allowed).mpr done.method]

theorem Occurs.deterministic (ok : step.valid = true)
    (seen : Occurs s k b step resources e) {other : Event}
    (run : Occurs s k b step resources other) : e = other :=
  ((dispatch_iff ok).mpr seen).symm.trans ((dispatch_iff ok).mpr run)

theorem Occurs.unchanged (run : Occurs s k b step resources e) (failed : e.success = false) :
    e.extent = b := by
  have eq : (resize b k step.request resources).1 = false := by rw [run.change,failed]
  have still := refused eq
  rw [run.change] at still
  exact still

theorem Occurs.resized (run : Occurs s k b step resources e) (ok : e.success = true) :
    resources = true ∧ step.request.index k = .ok e.extent.bytes ∧
    e.extent.bytes ≤ b.limit ∧ e.extent.limit = b.limit := by
  have eq : (resize b k step.request resources).1 = true := by rw [run.change,ok]
  obtain ⟨enough,n,request,within,installed⟩ := permitted eq
  rw [run.change] at installed
  have ext : e.extent = ⟨n,b.limit⟩ := installed
  rw [ext]
  exact ⟨enough,request,within,rfl⟩

def Event.copied (e : Event) (b : Extent) (h : Bytes) :=
  reallocate b (e.success,e.extent) h

def Event.commit (e : Event) (s : Setup) (k : Element) (little : Bool) (b : Extent) (h : Bytes) :=
  stores s k little (e.outcome.writes.targets s.count) (e.copied b h)

theorem Occurs.read (run : Occurs s k b step resources e) {h : Bytes} (zero : ZeroBlock h)
    {effects : Effects} (normal : e.outcome = .normal effects) {i : Nat} (index : i < s.count)
    (little : Bool) :
    (span s k little i).start + (format k).width ≤ e.extent.bytes ∧
    (format k).decode ((span s k little i).read (e.copied b h)) = zeroValue k := by
  have proof := run.method
  generalize e.outcome = outcome at proof normal
  cases proof with
  | live fits _ => exact read_zero (zero_resize zero _ _) fits index little
  | abrupt _ _ => cases normal

theorem Occurs.write (run : Occurs s k b step resources e) {i : Nat}
    (hit : i ∈ e.outcome.writes.targets s.count) (little : Bool) :
    i < s.count ∧ (span s k little i).start + (format k).width ≤ e.extent.bytes ∧
    (format k).encode (zeroValue k) = some (0,false) := by
  have bound := Mutation.valid hit
  have fits : (s.layout k).view.Fits e.extent.bytes := by
    have proof := run.method
    generalize e.outcome = outcome at proof hit
    cases proof with
    | live fits _ => exact fits
    | abrupt _ _ => cases hit
  exact ⟨bound,within fits bound little,(codec k).2.2⟩

theorem preserved (e : Event) (s : Setup) (k : Element) (little : Bool) (b : Extent)
    {h : Bytes} (zero : ZeroBlock h) : ZeroBlock (e.commit s k little b h) :=
  stores_zero (zero_resize zero _ _) _ _ _ _

theorem frame (e : Event) (s : Setup) (k : Element) (little : Bool) (b : Extent) (h : Bytes)
    {id : ObjectId} (other : id ≠ bufferId) (i : Nat) :
    e.commit s k little b h id i = h id i := by
  rw [Event.commit,stores_frame _ _ _ _ _ other,Event.copied,reallocate]
  exact ite_eq_right (fun eq => other eq.2)

theorem Occurs.validation_first (run : Occurs s k b step resources e)
    (bad : e.extent.bytes < s.endByte k) :
    e.outcome = .bounds ∧ e.outcome.writes.targets s.count = [] := by
  have proof := run.method
  generalize e.outcome = outcome at proof ⊢
  cases proof with
  | live inside _ => exact False.elim (Nat.not_le_of_gt bad ((geometry ..).mp inside))
  | abrupt _ _ => exact ⟨rfl,rfl⟩

end JsProof.Test262.TypedArrayResize
