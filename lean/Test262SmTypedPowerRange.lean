import Test262SmTypedPowerNumbers

/-!
The target is a fresh ordinary zero-length ArrayBuffer. Distinguish wrong alignment, a valid offset beyond the end, and excessive element count. The error preserves the backing object for the following probes. A deliberately unconstrained host response demonstrates why a hypothesis matters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPower
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)

open Objects.Compound.Power (Engine Inputs ExactAt)
open TypedArrays.Region (Constructed run Fault Extent)
open Compound.ArithmeticNumber (sum)


open Buffers (Slots)

def block := Slots.array 0 none
def observed : Slots → Capacity
  | .array n _ | .shared n _ => .live n
  | .detached _ => .detached

def measured (x : Number) (h : Slots) := (DataViews.toIndex x,h)
def input (e : Element) (length : Bool) (x : Number) : TypedArrays.Region.Input Slots :=
  if length then ⟨e,bufferId,true,measured (.ofNat 0),some (measured x),observed⟩
  else ⟨e,bufferId,true,measured x,none,observed⟩

def reason (e : Element) (length : Bool) (n : Nat) : Fault :=
  if length then .capacity else if n % e.bytes = 0 then .offsetRange else .misaligned

theorem reason_range (e : Element) (b : Bool) (n : Nat) :
    (reason e b n).error = .rangeError := by
  unfold reason
  split
  · rfl
  · split <;> rfl

theorem out_of_bounds (e : Element) (b : Bool) {x : Number} {n}
    (converted : DataViews.toIndex x = .ok n) (positive : 0 < n) :
    Constructed (input e b x) targetId block (.error (reason e b n),block) := by
  have read : measured x block = (.ok n,block) := by rw [measured,converted]
  cases b with
  | true =>
    have large : 0 < 0+n*e.bytes := by
      rw [Nat.zero_add]
      exact Nat.mul_pos positive e.positive
    exact .aligned (start:=0) rfl (Nat.zero_mod _) (.supplied rfl read
      (.failed (size:=0) rfl (.excessive large)))
  | false =>
    by_cases align : n % e.bytes = 0
    · have result : reason e false n = .offsetRange := by
        unfold reason
        rw [ite_eq_right (by decide),ite_eq_left align]
      rw [result]
      exact .aligned read align (.omitted rfl (.failed (size:=0) rfl
        (.outside (fun _ => Nat.zero_mod _) positive)))
    · have result : reason e false n = .misaligned := by
        unfold reason
        rw [ite_eq_right (by decide),ite_eq_right align]
      rw [result]
      exact .misaligned read align

def Rejected (engine : Engine) (e : Element) (p : Probe) :=
  ∃ x why, p.eval e engine = some x ∧
    Constructed (input e p.length x) targetId block (.error why,block) ∧
    why.error = .rangeError

theorem rejected {engine} (accurate : Exact engine) (e : Element) (p : Probe) :
    Rejected engine e p := by
  obtain ⟨value,index,positive⟩ := calculated accurate p e
  exact ⟨_,_,value,out_of_bounds _ _ index positive,reason_range _ _ _⟩

theorem fixed_reason {engine e} {p : Probe} (ok : Exact engine) {x result}
    (value : p.eval e engine = some x)
    (other : Constructed (input e p.length x) targetId block result) :
    result = (.error (reason e p.length (p.index e)),block) := by
  obtain ⟨given,index,positive⟩ := calculated ok p e
  cases Option.some.inj (value.symm.trans given)
  exact other.unique (out_of_bounds _ _ index positive)

-- A countermodel of the unconstrained engine parameter. No claim is
-- made that any conforming engine returns this approximation.
def displaced : Engine := fun _ _ => .ofNat 1
def leading : Probe := ⟨false,.signed,.minusWidth⟩
def empty : TypedArrays.Witness := ⟨targetId,⟨.int8,bufferId,0,some 0⟩,.live 0⟩

theorem shift_zero : leading.eval .int8 displaced = some (.ofNat 0) := by kernel_rfl
theorem live_zero :
    Constructed (input .int8 false (.ofNat 0)) targetId block (.ok empty,block) :=
  .aligned (start:=0) rfl (Nat.zero_mod _)
    (.omitted rfl (.success (size:=0) rfl (.implicit rfl (Nat.zero_mod _) (Nat.le_refl _))))

theorem counterexample : ¬ Rejected displaced .int8 leading := by
  rintro ⟨_,_,supplied,run,_⟩
  cases Option.some.inj (supplied.symm.trans shift_zero)
  cases run.unique live_zero

end JsProof.Test262.SmTypedPower
