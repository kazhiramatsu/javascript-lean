import JModelThisEntry
import Test262ThisNest

/-!
Enter ordinary closures in source order. A directive takes effect when
its own declaration is reached. The prefix trace and its receivers are
therefore stable under all choices of the remaining nested declarations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ThisPath
open Test262 Test262.ThisNest
open DescriptorScripts (Store V)
open Flow.Linear (Code)
open AsyncMachine (Ends)

variable {h t : Store} {mode : Bool} {cs : List Closure} {vs : List V}

def descend (mode : Bool) : List Closure → Code Store (List V)
  | [] => .done []
  | c::ds =>
    (ThisEntry.receive (c.mode mode) .undef).bind fun v =>
      (descend (c.mode mode) ds).bind fun tail => .done (v::tail)

def values (mode : Bool) : List Closure → List V
  | [] => []
  | c::ds => bare (c.mode mode) :: values (c.mode mode) ds

theorem enters (mode : Bool) (cs : List Closure) (h : Store) :
    Ends (descend mode cs) h (values mode cs) h := by
  induction cs generalizing mode with
  | nil => exact AsyncMachine.relation.mpr .done
  | cons c ds ih =>
    exact AsyncMachine.bind.mpr ⟨_,_,ThisEntry.receive_iff.mpr (entered (c.mode mode) h).2,
      AsyncMachine.bind.mpr ⟨_,_,ih (c.mode mode),AsyncMachine.relation.mpr .done⟩⟩

theorem descend_iff :
    Ends (descend mode cs) h vs t ↔ values mode cs = vs ∧ h = t := by
  constructor
  · exact AsyncMachine.unique (enters mode cs h)
  · rintro ⟨rfl,rfl⟩
    exact enters ..

theorem concat (mode : Bool) (left right : List Closure) :
    values mode (left ++ right) = values mode left ++ values (effective mode left) right := by
  induction left generalizing mode with
  | nil => rfl
  | cons c ds ih =>
    rw [List.cons_append,values,values,effective,List.cons_append,ih]

theorem count (mode : Bool) (cs : List Closure) : (values mode cs).length = cs.length := by
  induction cs generalizing mode with
  | nil => rfl
  | cons c cs ih => rw [values,List.length_cons,List.length_cons,ih]

theorem cut {left right : List Closure} :
    Ends (descend mode (left ++ right)) h vs t ↔
    ∃ front back u, Ends (descend mode left) h front u ∧
      Ends (descend (effective mode left) right) u back t ∧ front ++ back = vs := by
  constructor
  · intro ok
    obtain ⟨rfl,rfl⟩ := descend_iff.mp ok
    exact ⟨_,_,_,enters ..,enters ..,(concat ..).symm⟩
  · rintro ⟨front,back,u,before,after,rfl⟩
    obtain ⟨rfl,rfl⟩ := descend_iff.mp before
    obtain ⟨rfl,rfl⟩ := descend_iff.mp after
    exact descend_iff.mpr ⟨concat ..,rfl⟩

theorem focus {left right : List Closure} {c : Closure}
    (run : Ends (descend mode (left ++ c :: right)) h vs t) :
    ∃ front v back, front.length = left.length ∧ vs = front ++ v :: back ∧
      Ends (descend mode left) h front h ∧
      Ends (ThisEntry.receive (effective mode (left ++ [c])) .undef) h v h ∧
      Ends (descend (effective mode (left ++ [c])) right) h back t ∧
      (classified v = GeneratorMeta.str "undefined" ↔ mode = true ∨
        ∃ a ∈ left ++ [c], a.directive = true) := by
  obtain ⟨rfl,rfl⟩ := descend_iff.mp run
  rw [concat,values]
  refine ⟨_,_,_,count ..,rfl,enters ..,?_,?_,?_⟩
  · rw [ThisNest.append]
    exact ThisEntry.receive_iff.mpr (entered ..).2
  · rw [ThisNest.append]
    exact enters ..
  · rw [← absent_iff,ThisNest.append]
    rfl

end JsProof.JSCert.Registered.ThisPath
