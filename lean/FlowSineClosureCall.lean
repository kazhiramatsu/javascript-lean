import FlowSineClosureCreate

/-!
The two calls are sequenced. The denominator is fetched again only
after subtraction. Both supported function identities yield a unique
sample for every implementation and every input, including NaN.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SineClosureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId Heap)
open GeneratorMeta (V key ascii)
open Values (Number Text)
open FunctionNewComposition (ordinary ordinary_eq)
open SineClosure (Approx Sample Computes sine wrap wrapper factory returned callback
  allocate builtins delta half difference global visible)
open Compound.BinaryArithmetic (sum quotient)
variable {strict wrapped : Bool} {impl : Approx} {x : Number} {s : Sample}
  {t : Object} {p : SineClosure.Program} {out : SineClosure.Result}

def readNumber (f : FunctionReturn.Frame) (name : String) : Code (Heap Unit) Number :=
  fetch (f.get name) fun
    | .primitive (.number value) => .done value
    | _ => .blocked "expected Number"

def readFunction (f : FunctionReturn.Frame) : Code (Heap Unit) ObjectId :=
  fetch (f.get "f") fun
    | .object i => .done i
    | _ => .blocked "expected callback"

def calculate (impl : Approx) (strict : Bool) (cb : ObjectId) (x : Number) :
    Code (Heap Unit) Sample :=
  let f := returned (factory strict cb delta) x
  (readFunction f).bind fun left =>
  (readNumber f "x").bind fun arg =>
  (readNumber f "dx").bind fun dx =>
  fetch (sum arg dx) fun shifted =>
    (invoke impl strict left shifted).bind fun a =>
    (readFunction f).bind fun right =>
    (readNumber f "x").bind fun y =>
    (invoke impl strict right y).bind fun b =>
    fetch (difference a b) fun gap =>
      (readNumber f "dx").bind fun divisor =>
        fetch (quotient gap divisor) fun result => .done ⟨shifted,a,b,gap,result⟩

theorem sample (strict wrapped : Bool) (ok : Computes impl x s) :
    Trace (calculate impl strict (callback wrapped) x) allocate.memory s allocate.memory := by
  let cb := callback wrapped
  let f := returned (factory strict cb delta) x
  have function : readFunction f = .done cb := rfl
  have argument : readNumber f "x" = .done x := rfl
  have shift : readNumber f "dx" = .done delta := rfl
  unfold calculate
  dsimp only
  rw [function,argument,shift]
  dsimp only [Flow.Plan.bind]
  rw [ok.shifted,fetch,Trace,trace_iff,sequence,called]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,called]
  dsimp only [Bind.bind,Option.bind]
  rw [←ok.left,←ok.right,ok.subtract,fetch,ok.divide,fetch]
  rfl

theorem calculate_eq (impl strict wrapped x) :
    effect (calculate impl strict (callback wrapped) x) allocate.memory =
      (SineClosure.calculate impl strict (callback wrapped) x).map fun v => (v,allocate.memory) := by
  obtain ⟨s,ok,both⟩ := SineClosure.total impl x
  rw [both strict wrapped];exact trace_iff.mp (sample strict wrapped ok)

theorem calculate_iff {h} :
    Trace (calculate impl strict (callback wrapped) x) allocate.memory s h ↔
      Computes impl x s ∧ h = allocate.memory := by
  constructor
  · intro done
    obtain ⟨z,ok,_⟩ := SineClosure.total impl x
    have eq := (trace_iff.mp (sample strict wrapped ok)).symm.trans (trace_iff.mp done)
    cases eq
    exact ⟨ok,rfl⟩
  · rintro ⟨ok,rfl⟩;exact sample strict wrapped ok

end JsProof.Test262.SineClosureComposition
