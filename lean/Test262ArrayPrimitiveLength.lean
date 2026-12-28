import Test262ArrayPrimitiveElement

/-!
A refused length write is outside the shared two-mode profile.
The successful and abrupt cases are proven against the public
assignment semantics with the strict flag universally quantified.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open Arrays

open SetLength (Converted Applied Sets Invoked)

def rhs : V := .object objectId

def reported : Outcome EventLog Bool → Option Answer
  | (.normal false,_) => none
  | (.normal true,t) => some (.normal rhs,t)
  | (.throwValue e,t) => some (.throwValue e,t)
  | (.typeError,t) => some (.typeError,t)

def assign (m : Methods) : Option Answer :=
  (SetLength.set (ops m) receiver rhs (initial m)).bind reported

def Assigned (m : Methods) (out : Answer) :=
  ∃ result, Sets (ops m) receiver rhs (initial m) result ∧ reported result = some out

variable {m : Methods} {out : Answer} {t u : Memory}

theorem assign_iff : assign m = some out ↔ Assigned m out := by
  constructor
  · intro ok
    obtain ⟨r,a,b⟩ := unpack ok
    exact ⟨r,SetLength.set_iff.mp a,b⟩
  · rintro ⟨r,a,b⟩
    exact repack (SetLength.set_iff.mpr a) b

theorem Assigned.each_mode (done : Assigned m out) (strict : Bool) :
    Invoked (ops m) receiver (.assign strict rhs) (initial m) out := by
  obtain ⟨⟨status,h⟩,read,final⟩ := done
  refine ⟨_,read,?_⟩
  cases status with
  | normal b => cases b <;> cases final <;> cases strict <;> rfl
  | throwValue | typeError => cases final <;> cases strict <;> rfl

theorem Assigned.both (done : Assigned m (.normal rhs,t)) :
    ∃ first h second u, Converted (ops m).numbers rhs (initial m) (.normal first,h) ∧
      Converted (ops m).numbers rhs h (.normal second,u) ∧
      SetLength.compare first second = true := by
  obtain ⟨⟨status,h⟩,read,final⟩ := done
  cases status with
  | normal b =>
    cases b with
    | false => cases final
    | true =>
      cases read with
      | write node own applied =>
        obtain ⟨n,a,x,z,_,_,_,_,one,two,ok,_⟩ :=
          (SetLength.normal_iff (v:=rhs) rfl).mp applied
        exact ⟨n,a,x,z,one,two,ok⟩
  | _ => cases final

theorem failed_call {e} (failed : Converted (ops m).numbers rhs (initial m) (.throwValue e,t)) :
    assign m = some (.throwValue e,t) := by
  have ok : Sets (ops m) receiver rhs (initial m) (.throwValue e,t) :=
    .write (o:=fresh) (old:=num 0) rfl rfl (SetLength.first_abrupt rfl failed)
  exact assign_iff.mpr ⟨_,ok,rfl⟩
end JsProof.Test262.ArrayPrimitive
