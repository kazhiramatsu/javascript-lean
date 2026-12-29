import Test262IteratorRealmResultArray

/-! Cross-realm calls on a local array iterator. The second
collection evaluates in the heap returned by the first call.
The identity comparison uses the very same iterator twice. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRealmResult
open Objects Values
open IteratorRealms
open IteratorTrace (Memory)
open GeneratorMeta (guarded)

structure Trial where
  input : List Nat
  localArray : Bool
  guestArray : Bool
  deriving Repr, Lean.ToExpr

inductive Program where
  | arrays (first second : Trial)
  | wrappers (input : List Nat) (same different : Bool)
  deriving Repr, Lean.ToExpr

def ready (h : Memory) : Side → Bool
  | .main => true
  | .guest => IteratorRealmError.method h Side.guest.prototype .toArray .guest

def collectCase (h : Memory) (r : Side) (p : Trial) : Option Memory := do
  guard (ready h r)
  let (i,t) ← values h (items p.input)
  let (a,u) ← collect r t i (items p.input)
  guard (instanceCheck u a .main p.localArray)
  guard (instanceCheck u a .guest p.guestArray)
  return u

def TrialPassed (h : Memory) (r : Side) (p : Trial) (u : Memory) :=
  (r = .guest → IteratorRealmError.MethodRead h Side.guest.prototype .toArray .guest) ∧
    ∃ i t a, Source h (items p.input) i t ∧ Collected r t i (items p.input) a u ∧
      Instance u a .main p.localArray ∧ Instance u a .guest p.guestArray

theorem passed {h r p u} (ok : collectCase h r p = some u) : TrialPassed h r p u := by
  obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,t⟩,input,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨a,z⟩,filled,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,two,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  refine ⟨?_,i,t,a,source input,collected filled,instance_checked (guarded one),
    instance_checked (guarded two)⟩
  intro guest
  cases guest
  exact IteratorRealmError.read_method (guarded first)

def run : Program → Option Memory
  | .arrays a b => do
    let h ← collectCase initial .main a
    collectCase h .guest b
  | .wrappers input same different => do
    let (i,h) ← values initial (items input)
    let (first,t) ← convert h i .main
    guard (decide (decide (i = first.id) = same))
    let (second,u) ← convert t i .guest
    guard (decide (decide (i ≠ second.id) = different))
    return u

def Verified : Program → Prop
  | .arrays a b => ∃ h t, TrialPassed initial .main a h ∧ TrialPassed h .guest b t
  | .wrappers input same different =>
    ∃ i h first t second u, Source initial (items input) i h ∧
      ObtainedFrom h i .main first t ∧ (i = first.id ↔ same = true) ∧
      ObtainedFrom t i .guest second u ∧ (i ≠ second.id ↔ different = true)

def check (p : Program) := (run p).isSome

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases final : run p with
  | none => rw [final] at ok; cases ok
  | some z =>
    cases p with
    | arrays a b =>
      rw [run] at final
      obtain ⟨t,one,two⟩ := Assign.bind_some_iff.mp final
      exact ⟨t,z,passed one,passed two⟩
    | wrappers input same different =>
      rw [run] at final
      obtain ⟨⟨i,h⟩,made,rest⟩ := Assign.bind_some_iff.mp final
      obtain ⟨⟨first,t⟩,one,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,localCheck,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨second,u⟩,two,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,guestCheck,_⟩ := Assign.bind_some_iff.mp rest
      refine ⟨i,h,first,t,second,u,source made,obtained one,?_,obtained two,?_⟩
      · rw [← of_decide_eq_true (guarded localCheck),decide_eq_true_eq]
      · rw [← of_decide_eq_true (guarded guestCheck),decide_eq_true_eq]

end JsProof.Test262.IteratorRealmResult
