import ObjectArgumentList

/-!
ECMA-262 (2025) §§20.2.3.1 and 28.1.1. A non-callable target is
rejected before the first observable read. For object argument lists the
two methods share the same Get / conversion / call sequence. Only
Function.prototype.apply accepts null and undefined as empty lists.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.FunctionDispatch.Effects
open ArraySearch (Ops Offset toLength truncate)
open Assign (lengthKey indexKey)

variable {S : Type} {ops : Ops S} {i : ObjectId} {h s t : Heap S}
  {k n budget : Nat} {xs : List Value} {error : Option Value}
variable {enabled : Heap S → ObjectId → Bool} {target arg array : Value} {j : ObjectId}
  {invoke : Invoke S} {v : Value}

inductive Method where
  | function | reflect
  deriving DecidableEq, Repr, Lean.ToExpr

def applyWith (m : Method) (enabled : Heap S → ObjectId → Bool) (ops : Ops S)
    (budget : Nat) (invoke : Invoke S) (h : Heap S) (target arg array : Value) :
    Option (Outcome S Value) :=
  match m,array with
  | .reflect,.primitive _ | .reflect,.symbol _ => some (.typeError,h)
  | _,_ => run enabled (provide ops budget) invoke h arg (.apply array) target

variable {m : Method}

theorem blocked (bad : ∀ id, target = .object id → enabled h id = false) :
    applyWith m enabled ops budget invoke h target arg array = some (.typeError,h) := by
  cases m <;> cases array <;> first | rfl | exact noncallable bad

theorem nullish_list (on : enabled h i = true)
    (nil : array = .primitive .null ∨ array = .undef) :
    applyWith .function enabled ops budget invoke h (.object i) arg array =
        invoke h i arg [] ∧
    applyWith .reflect enabled ops budget invoke h (.object i) arg array =
        some (.typeError,h) := by
  rcases nil with rfl | rfl <;>
    simp [applyWith,run,on,forward,collect,Value.undef,Outcome.bind]

theorem object_list :
    applyWith m enabled ops budget invoke h target arg (.object j) =
      run enabled (provide ops budget) invoke h arg (.apply (.object j)) target := by
  cases m <;> rfl

theorem dispatch (on : enabled h i = true) :
    applyWith m enabled ops budget invoke h (.object i) arg (.object j) =
      chain (provide ops budget h j) (fun xs s => invoke s i arg xs) := by
  rw [object_list,run,on]
  rfl

theorem returned_iff (on : enabled h i = true) :
    applyWith m enabled ops budget invoke h (.object i) arg (.object j) =
        some (.normal v,t) ↔
    ∃ xs s, Collected ops h j budget xs s ∧ invoke s i arg xs = some (.normal v,t) := by
  rw [dispatch on,chain_ok]
  constructor
  · rintro ⟨xs,s,steps,result⟩
    exact ⟨xs,s,collected_iff.mp steps,result⟩
  · rintro ⟨xs,s,steps,result⟩
    exact ⟨xs,s,collected_iff.mpr steps,result⟩

theorem aborted_iff (on : enabled h i = true) :
    applyWith m enabled ops budget invoke h (.object i) arg (.object j) =
        some (failure error,t) ↔
    Failed ops h j budget error t ∨
      ∃ xs s, Collected ops h j budget xs s ∧ invoke s i arg xs = some (failure error,t) := by
  rw [dispatch on,chain_bad]
  refine or_congr failed_iff ?_
  constructor
  · rintro ⟨xs,s,steps,result⟩
    exact ⟨xs,s,collected_iff.mp steps,result⟩
  · rintro ⟨xs,s,steps,result⟩
    exact ⟨xs,s,collected_iff.mpr steps,result⟩

theorem Collected.call (steps : Collected ops h j budget xs s) (on : enabled h i = true) :
    applyWith m enabled ops budget invoke h (.object i) arg (.object j) = invoke s i arg xs := by
  rw [dispatch on,chain,collected_iff.mpr steps]
  rfl

theorem Failed.noCall (bad : Failed ops h j budget error t) (on : enabled h i = true) :
    applyWith m enabled ops budget invoke h (.object i) arg (.object j) =
      some (failure error,t) :=
  (aborted_iff on).mpr (.inl bad)

theorem Failed.excludes (bad : Failed ops h i budget error t) (other : Nat) :
    ¬ Collected ops h i other xs s := by
  rintro ⟨n,u,read,room,seen⟩
  have eq := collected_iff.mpr (show Collected ops h i (max budget other) xs s from
    ⟨n,u,read,Nat.le_trans room (Nat.le_max_right _ _),seen⟩)
  have more : Failed ops h i (max budget other) error t := by
    rcases bad with bad | bad | ⟨a,r,ok,m,vs,w,range,free,rest,hit⟩
    · exact .inl bad
    · exact .inr (.inl bad)
    exact .inr (.inr ⟨a,r,ok,m,vs,w,range,Nat.lt_of_lt_of_le free (Nat.le_max_left _ _),rest,hit⟩)
  rw [failed_iff.mpr more] at eq
  cases error <;> cases eq

end JsProof.Objects.FunctionDispatch.Effects
