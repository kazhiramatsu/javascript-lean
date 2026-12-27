import Test262KeyedTableEval

/-!
The left side of a sameValue comparison runs before the right side.
Bare assert requires the boolean true. Negation first performs
ToBoolean. The throws form accepts only a checked TypeError execution,
including any state produced by earlier successful calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

def writable (s : State) (b : Binding) (x : String) : Bool :=
  match b with
  | .constant => (ObjectBox.lookup s.heap x).isNone
  | .mutableVar => !s.consts.contains x
  | .update => !s.consts.contains x && (ObjectBox.lookup s.heap x).isSome

def assign (s : State) (b : Binding) (x : String) (v : V) : State :=
  let consts := match b with
    | .constant => x::s.consts
    | _ => s.consts
  {s with heap := ObjectBox.put s.heap x v,consts := consts}

def asserted (positive : Bool) (v : V) : Bool :=
  if positive then decide (v = flag true) else !(ObjectBox.truth v)

def raises (s : State) (e : Expr) : Option State := do
  let (.typeError,t) ← eval s e | none
  return t

def run (s : State) : Command → Option State
  | .bind b x e => do
    guard (writable s b x)
    let (v,t) ← normal s e
    return assign t b x v
  | .run e => do
    let (_,t) ← normal s e
    return t
  | .same equal a b => do
    let (v,t) ← normal s a
    let (w,u) ← normal t b
    guard (decide (decide (v = w) = equal))
    return u
  | .truth positive e => do
    let (v,t) ← normal s e
    guard (asserted positive v)
    return t
  | .belongs x b => do
    let answer ← belongs s x b
    guard answer
    return s
  | .raises e => raises s e

def Step (s z : State) : Command → Prop
  | .bind b x e => writable s b x = true ∧ ∃ v t, Evaluates s e (.normal v) t ∧
      z = assign t b x v
  | .run e => ∃ v, Evaluates s e (.normal v) z
  | .same equal a b => ∃ v t w, Evaluates s a (.normal v) t ∧ Evaluates t b (.normal w) z ∧
      decide (v = w) = equal
  | .truth positive e => ∃ v, Evaluates s e (.normal v) z ∧ asserted positive v = true
  | .belongs x b => Belongs s x b ∧ z = s
  | .raises e => Evaluates s e .typeError z

variable {s t z : State} {e : Expr} {cmd : Command}

theorem raises_iff : raises s e = some z ↔ Evaluates s e .typeError z := by
  constructor
  · intro ok
    obtain ⟨⟨reply,_⟩,ran,done⟩ := unpack ok
    cases reply <;> cases done
    exact eval_iff.mp ran
  · intro ok; exact repack (eval_iff.mpr ok) rfl

theorem step_iff : run s cmd = some z ↔ Step s z cmd := by
  cases cmd with
  | bind b x e =>
    constructor
    · intro ok
      obtain ⟨_,can,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
      cases done
      exact ⟨guarded can,_,_,normal_iff.mp ran,rfl⟩
    · rintro ⟨can,_,_,ran,rfl⟩
      exact repack (x := ()) (by rw [can];rfl) (repack (normal_iff.mpr ran) rfl)
  | run e =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
      cases done
      exact ⟨_,normal_iff.mp ran⟩
    · rintro ⟨_,ran⟩; exact repack (normal_iff.mpr ran) rfl
  | same equal a b =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,left,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,right,ok⟩ := unpack ok
      obtain ⟨_,test,done⟩ := unpack ok
      cases done
      exact ⟨_,_,_,normal_iff.mp left,normal_iff.mp right,of_decide_eq_true (guarded test)⟩
    · rintro ⟨_,_,_,left,right,eq⟩
      exact repack (normal_iff.mpr left) (repack (normal_iff.mpr right)
        (repack (x := ()) (by rw [decide_eq_true eq];rfl) rfl))
  | truth pos e =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,ran,ok⟩ := unpack ok
      obtain ⟨_,test,done⟩ := unpack ok
      cases done
      exact ⟨_,normal_iff.mp ran,guarded test⟩
    · rintro ⟨_,ran,test⟩
      exact repack (normal_iff.mpr ran) (repack (x := ()) (by rw [test];rfl) rfl)
  | belongs x b =>
    constructor
    · intro ok
      obtain ⟨_,ran,ok⟩ := unpack ok
      obtain ⟨_,test,done⟩ := unpack ok
      rw [guarded test] at ran
      cases done
      exact ⟨belongs_iff.mp ran,rfl⟩
    · rintro ⟨ok,rfl⟩
      exact repack (belongs_iff.mpr ok) (repack (x := ()) rfl rfl)
  | raises e => exact raises_iff
end JsProof.Test262.KeyedTable
