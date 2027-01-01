import FlowDataViewOrder
import ObjectDataViewAllocation

/-!
The offset and length conversions are separate plans. The first
length check uses the snapshot taken after offset conversion, even
when a supplied length conversion changes the buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewCreation
open Objects DataViews Construction Flow.Linear
open DataViewFlow (Trace Coerce Converts)
variable {S : Type} {s t : S} {input : Input S} {offset : Coerce S Nat}
  {count : Option (Coerce S Nat)} {create : Coerce S Created} {allocate : Allocate S}


inductive Counts : Option (Coerce S Nat) → Option (Conversion S Nat) → Prop
  | absent : Counts none none
  | supplied {code f} : Converts code f → Counts (some code) (some f)

def lengthFrom (fixed : Bool) (count : Option (Coerce S Nat)) (buf start size : Nat) :
    Code S (Except Fault Candidate) :=
  match count with
  | none => .done (.ok ⟨⟨buf,start,implicitLength fixed size start⟩,size,false⟩)
  | some convert => convert.bind fun
    | .error e => .done (.error (.length e))
    | .ok n =>
      if start + n ≤ size then .done (.ok ⟨⟨buf,start,some n⟩,size,true⟩)
      else .done (.error .initialLength)

theorem length_eq (law : Counts count input.count) (buf start size : Nat) (s : S) :
    effect (lengthFrom input.fixed count buf start size) s =
      some (extent input buf start size s) := by
  obtain ⟨target,b,fixed,off,len,watch⟩ := input
  cases law with
  | absent => rfl
  | @supplied code f runs =>
    rw [lengthFrom,Flow.Linear.sequence,runs,extent]
    dsimp only
    cases f s with
    | mk result next =>
      cases result with
      | error => rfl
      | ok n =>
        dsimp only [Bind.bind,Option.bind]
        split <;> rfl

def first (input : Input S) (offset : Coerce S Nat) (count : Option (Coerce S Nat)) :
    Code S (Except Fault Candidate) :=
  if input.newTarget then
    match input.buffer with
    | none => .done (.error .brand)
    | some buf =>
      offset.bind fun
      | .error e => .done (.error (.offset e))
      | .ok start => .read fun after =>
        match input.observe after buf with
        | .detached => .done (.error .detachedBefore)
        | .live size =>
          if start ≤ size then lengthFrom input.fixed count buf start size
          else .done (.error .initialOffset)
  else .done (.error .missingTarget)

theorem first_eq (idx : Converts offset input.offset) (len : Counts count input.count) (s : S) :
    effect (first input offset count) s = some (beginView input s) := by
  rw [first,beginView]
  split
  · cases input.buffer with
    | none => rfl
    | some buf =>
      dsimp only
      rw [Flow.Linear.sequence,idx]
      cases input.offset s with
      | mk result mid =>
        cases result with
        | error => rfl
        | ok start =>
          dsimp only [Bind.bind,Option.bind]
          rw [effect]
          cases input.observe mid buf with
          | detached => rfl
          | live size =>
            dsimp only
            split
            · exact length_eq len buf start size mid
            · rfl
  · rfl

theorem first_iff (idx : Converts offset input.offset) (len : Counts count input.count)
    {out : Except Fault Candidate} :
    Trace (first input offset count) s out t ↔ Begins input s (out,t) := by
  rw [Trace,trace_iff,first_eq idx len,Option.some.injEq,begins_iff]

end JsProof.Test262.DataViewCreation
