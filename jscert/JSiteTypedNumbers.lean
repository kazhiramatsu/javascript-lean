import JSiteTypedFields

/-!
The overloaded apply helper is selected by the signature of its operator
and its operands. A successful well-typed invocation returns an integer or
a number in the corresponding branch. No arithmetic accuracy claim about
the floating point model follows from this representation result.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total Objects SiteModel Values
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {a b c s : Ty} {k : String}

theorem nullary (r : route k 0 = some (k,0,"compute"))
    (h : Stable s ((compute {} k []).getD (.fault k))) : Produces k [] s := by
  intro _ args
  cases args
  exact computed (xs:=[]) r (fun _ => h)

theorem simple (r : route k 0 = some (k,0,"node"))
    (h : Stable s (atom k)) : Produces k [] s := by
  intro _ args
  cases args
  exact stored (xs:=[]) r h

theorem typedTriple (r : route k 3 = some (k,3,"compute"))
    (f : ∀ x y z, Stable a x → Stable b y → Stable c z →
       x.ok = true → y.ok = true → z.ok = true →
       Stable s ((compute {} k [x,y,z]).getD (.fault k))) :
    Produces k [a,b,c] s := by
  intro _ args
  cases args with
  | @cons _ x _ _ hx tail =>
    cases tail with
    | @cons _ y _ _ hy tail =>
      cases tail with
      | @cons _ z _ _ hz tail =>
        cases tail
        exact computed (xs:=[x,y,z]) r (fun ok => f x y z hx hy hz
          (Site.first ok) (Site.first (Site.rest ok)) (Site.first (Site.rest (Site.rest ok))))

theorem integer (i : Int) : Stable .t_int (.z i) := fun _ => ⟨i,rfl⟩
theorem number (n : Number) : Stable .t_number (num n) := fun _ => ⟨n,rfl⟩

theorem absolute : Produces "abs" [.t_int] .t_int := by
  apply unary r80
  intro x h ok
  obtain ⟨i,rfl⟩ := h ok
  exact integer i.natAbs

theorem modulo : Produces "JsNumber.modulo_32" [.t_int] .t_int := by
  apply unary r58
  intro x h ok
  obtain ⟨i,rfl⟩ := h ok
  exact integer (i % 32)

theorem bitComplement : Produces "JsNumber.int32_bitwise_not" [.t_int] .t_int := by
  apply unary r57
  intro x h ok
  obtain ⟨i,rfl⟩ := h ok
  exact integer (signed32 (-i-1))

theorem plus : Produces "+" [.t_int,.t_int] .t_int := by
  apply binary r40
  intro x y h g xok yok
  obtain ⟨i,rfl⟩ := h xok
  obtain ⟨j,rfl⟩ := g yok
  exact integer (i+j)

theorem minus : Produces "-" [.t_int,.t_int] .t_int := by
  apply binary r43
  intro x y h g xok yok
  obtain ⟨i,rfl⟩ := h xok
  obtain ⟨j,rfl⟩ := g yok
  exact integer (i-j)

theorem negate : Produces "JsNumber.neg" [.t_number] .t_number := by
  apply unary r60
  intro x h ok
  obtain ⟨n,rfl⟩ := h ok
  exact number n.negate

theorem toInteger : Produces "convert_number_to_integer" [.t_number] .t_number := by
  apply unary r151
  intro x h ok
  obtain ⟨n,rfl⟩ := h ok
  exact number (if n.isNaN then .posZero else if !n.isFinite then n else
    let i := truncated n
    if i == 0 && Binary64.negative n.bits then .negZero else .ofInt i)

theorem fromInteger : Produces "JsNumber.of_int" [.t_int] .t_number := by
  apply unary r62
  intro x h ok
  obtain ⟨n,rfl⟩ := h ok
  exact number (.ofInt n)

theorem int32 : Produces "JsNumber.to_int32" [.t_number] .t_int := by
  apply unary r63
  intro x h ok
  obtain ⟨n,rfl⟩ := h ok
  exact integer (signed32 (truncated n))

theorem uint32 : Produces "JsNumber.to_uint32" [.t_number] .t_int := by
  apply unary r65
  intro x h ok
  obtain ⟨n,rfl⟩ := h ok
  exact integer (truncated n % 4294967296)

theorem textLength : Produces "String.length" [.t_string] .t_int := by
  apply unary r72
  intro x _ _
  cases x with
  | val v =>
    cases v with
    | primitive d =>
      cases d with
      | text s => exact integer s.length
      | _ => exact fault _ "String.length"
    | _ => exact fault _ "String.length"
  | _ => exact fault _ "String.length"

theorem primNumber : Produces "convert_prim_to_number" [.t_prim] .t_number := by
  apply unary r152
  intro x _ _
  cases x with
  | val v =>
    cases v with
    | primitive d => exact number (toNum d)
    | _ => exact fault _ "convert_prim_to_number"
  | _ => exact fault _ "convert_prim_to_number"

theorem mathNumber (known : k ∈ "JsNumber.add" :: maths) (x y : Number) :
    Stable .t_number (math k x y) := by
  simp [maths] at known
  rcases known with rfl|rfl|rfl|rfl|rfl
  all_goals first | (change Stable .t_number (num _); exact number _) | skip
  simp only [math,Id.run,beq_self_eq_true,↓reduceIte]
  all_goals repeat' first | (change Stable .t_number (num _); exact number _) | split

theorem applyUnary : Produces "apply" [.t_unary,.t_number] .t_number := by
  apply binary r82
  intro x y h g xok yok
  obtain ⟨key,rfl,hk⟩ := h xok
  obtain ⟨n,rfl⟩ := g yok
  simp at hk
  rcases hk with rfl|rfl <;> change Stable .t_number (num _) <;> exact number _

theorem applyNumbers : Produces "apply" [.t_math,.t_number,.t_number] .t_number := by
  apply typedTriple r83
  intro x y z h g f xok yok zok
  obtain ⟨n,rfl⟩ := g yok
  obtain ⟨m,rfl⟩ := f zok
  exact mathNumber (h xok) n m

theorem bitInteger (known : k ∈ bitFns ++ shifts) (x y : Int) :
    Stable .t_int (bitsOp k x y) := by
  simp [bitFns,shifts] at known
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl <;>
    change Stable .t_int (T.z _) <;> exact integer _

theorem applyInts : Produces "apply" [.t_bits,.t_int,.t_int] .t_int := by
  apply typedTriple r83
  intro x y z h g f xok yok zok
  obtain ⟨n,rfl⟩ := g yok
  obtain ⟨m,rfl⟩ := f zok
  exact bitInteger (h xok) n m

end JsProof.JSCert.Typed.Stored
