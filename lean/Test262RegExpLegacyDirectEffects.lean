import Test262RegExpLegacyBag
import ObjectArrayDenseTrace
import ObjectFunctionDispatch

/-! The descriptor method receives the allocated descriptor object.
Function.prototype.call instead passes the first argument, without
boxing. The literal / / and {} only contribute distinct identities.
The arrays are dense, unchanged, and consumed in ascending order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyDirect
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess
open RegExpLegacyRealm
open IntrinsicOwn (Part Fresh Reads)
open RegExpLegacyBag
open Objects.ArrayCallback.Dense (buffer ops request events executes)
open Objects.FunctionDispatch (ListFrom Invoke)
abbrev V := Objects.Value

def enabled (_h : Store) (id : Nat) := (dispatch id).isSome
def invoke (cast : Convert Unit) : Invoke (State Unit) :=
  fun h i r args => some (call 0 cast i r args h)

def Rejected (cast : Convert Unit) (h : Store) (fn : Nat) (v : V) :=
  ∀ read : ListFrom (State Unit),
    FunctionDispatch.run enabled read (invoke cast) h v (.call []) (.object fn) =
      some (.typeError,h)

def Guarded (cast : Convert Unit) (fn : Nat) :=
  (dispatch fn).isSome = true ∧
  ∀ h r, r ≠ .object 0 → call 0 cast fn r [] h = (.typeError,h)

theorem guarded_get (cast : Convert Unit) (n : Name) : Guarded cast n.getter :=
  ⟨by rw [dispatched];rfl,fun _ _ ne => wrong_get ne⟩

theorem guarded_set (cast : Convert Unit) (b : Bool) : Guarded cast (setterId b) :=
  ⟨by rw [assigned];rfl,fun _ _ ne => wrong_set ne b⟩

theorem rejected {cast fn h r} (ok : Guarded cast fn) (ne : r ≠ .object 0) :
    Rejected cast h fn r := by
  intro read
  rw [FunctionDispatch.nullish (show enabled h fn = true from ok.1) (.inr (.inr rfl))]
  exact congrArg some (ok.2 h r ne)

def material (h : Store) (xs : List V) :=
  let (fn,t) := h.allocate (bare 1)
  let (id,u) := t.allocate (buffer none xs)
  (fn,id,u)

def Dense (cast : Convert Unit) (h : Store) (xs : List V) (p : V → Bool) :=
  let (fn,id,u) := material h xs
  ArrayCallback.Executes (ops (call 0 cast) fn p) u (request id fn)
    ⟨.normal .undef,u,events id fn 0 xs⟩

theorem dense {xs : List V} {p : V → Bool} (cast : Convert Unit) (h : Store)
    (size : xs.length ≤ Arrays.maxLength) (all : xs.all p = true) :
    Dense cast h xs p :=
  executes (call 0 cast) (h.allocate (bare 1)).1
    (Heap.node_allocate (h.allocate (bare 1)).2 (buffer none xs)) size all

def values : List V :=
  [.undef,.primitive .null,.object 10,.primitive (.flag true),.primitive (.flag false),
   .primitive (.number (.ofNat 0)),.primitive (.number (.ofNat 1)),
   .primitive (.text [115,116,114,105,110,103])]

def different (v : V) := decide (v ≠ .object 0)

structure CallsFailed (cast : Convert Unit) (h : Store) (j fn : Nat) : Prop where
  descriptor : call 0 cast fn (.object j) [] h = (.typeError,h)
  literal : Rejected cast h fn (.object 9)
  prototype : Rejected cast h fn (.object 3)
  trace : Dense cast h values different
  values : ∀ x ∈ values, Rejected cast (material h values).2.2 fn x

theorem sequence {cast fn h j} (ok : Guarded cast fn) (ne : j ≠ 0) :
    CallsFailed cast h j fn := by
  have all : values.all different = true := by decide
  refine ⟨ok.2 _ _ (fun eq => ne (Objects.Value.object.inj eq)),rejected ok (by decide),
    rejected ok (by decide),dense cast _ (by decide) all,?_⟩
  intro x member
  have accept : ∀ (xs : List V), xs.all different = true → x ∈ xs → x ≠ .object 0 := by
    intro xs
    induction xs with
    | nil => intro _ bad;cases bad
    | cons a xs ih =>
      intro yes mem
      rw [List.all_cons] at yes
      obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp yes
      cases mem with
      | head => exact of_decide_eq_true first
      | tail _ inRest => exact ih tail inRest
  exact rejected ok (accept values all member)

end JsProof.Test262.RegExpLegacyDirect
