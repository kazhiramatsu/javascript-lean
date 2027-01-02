import JFlowActionValue

/-!
Write a named local after evaluating the RHS. The old operand of a
compound assignment or update is captured before any subsequent writes.
Prefix updates return the new value and postfix updates the saved one.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Effects
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula
open Frames Integers Bindings

variable {A B C D : Type} {m : Module} {s t : World} {keys : List String}
  {rights : Rights} {f : InputsByName} {cs : Contracts} {key : String}
  {a b c e : Flow.Expr} {p : Action B} {q : Action D}
  {emit : A → B} {send : C → D} {xs : Journal.Log} {op : Binary}

def store (bound : key ∈ keys) (value : Int) :
    Checked m keys rights big (Act.assignLocal key (big value)) where
  compute _ := if rights key then ⟨.ok value,[(key,value)]⟩ else ⟨.error .typeError,[]⟩
  valid := by
    intro _
    split
    · exact .cons bound .nil
    · exact .nil
  needs _ _ _ := True
  covered := fun _ _ _ => trivial
  runs := by
    intro cs s f _ scope
    cases h : rights key with
    | true => exact Writes.written scope bound h
    | false => exact Writes.denied scope bound h
  required := fun _ _ => trivial

def assign (bound : key ∈ keys) (rhs : Numeric m keys rights e) :
    Numeric m keys rights (.assign (.ident key) e) :=
  (rhs.bind (Act.assignLocal key) (fun x => store bound x)).change
    (fun _ => Writes.assign_iff)

def modify (bound : key ∈ keys) (strict : ∀ v, shortCircuit op v = none)
    (rhs : Numeric m keys rights (.binary op (.ident key) e)) :
    Numeric m keys rights (.modify op (.ident key) e) :=
  (assign bound rhs).change (fun scope => Modify.eager_iff scope bound strict)

def atBinding (key : String) (k : Int → Action B)
    (code : ∀ old, Checked m keys rights emit (k old))
    (same : ∀ {cs s f out t}, Scope m s keys f rights →
      (Runs (guarded m cs) p s out t ↔ Runs (guarded m cs) (k (f key)) s out t)) :
    Checked m keys rights emit p where
  compute f := (code (f key)).compute f
  valid f := (code (f key)).valid f
  needs cs h f := (code (f key)).needs cs h f
  covered := fun ok h f => (code (f key)).covered ok h f
  runs := fun {_ _ f} gate scope => (same scope).mpr ((code (f key)).runs gate scope)
  required := fun {_ _ f _ _} scope run => (code (f key)).required scope ((same scope).mp run)

def update (bound : key ∈ keys) (inc post : Bool) :
    Numeric m keys rights (.update inc post (.ident key)) := by
  let k := fun old => Act.bind (Act.assignLocal key (big (Updates.delta inc old)))
    fun _ => Act.pure (if post then big old else big (Updates.delta inc old))
  let atOld : ∀ old, Checked m keys rights big (k old) := fun old =>
    (store (m:=m) (rights:=rights) bound (Updates.delta inc old)).thenValue _
      (fun _ => .ok (if post then old else Updates.delta inc old))
      (fun _ _ _ => by cases post <;> exact .done)
  exact atBinding key k atOld (fun scope => Updates.update_iff scope bound)

def short (bound : key ∈ keys) {choose : Int → Bool}
    (rule : ∀ i, shortCircuit op (big i) = some (choose i))
    (rhs : Numeric m keys rights e) :
    Numeric m keys rights (.modify op (.ident key) e) := by
  let k := fun old => Flow.replaceValue m (.localVar key) op old (eval m e)
  have atOld : ∀ old, Checked m keys rights big (k (big old)) := by
    intro old
    unfold k Flow.replaceValue
    rw [rule]
    cases choose old with
    | false => exact constant old
    | true => exact rhs.bind (Act.assignLocal key) fun x => store bound x
  exact atBinding key (fun i => k (big i)) atOld (fun scope => Modify.read_iff scope bound)

theorem updated (scope : Scope m s keys f rights) (bound : key ∈ keys)
    (allowed : rights key = true) (inc post : Bool) {sys : Machine} :
    Runs sys (eval m (.update inc post (.ident key))) s
      (.ok (big (if post then f key else Updates.delta inc (f key))))
      (changed s key (Updates.delta inc (f key))) := by
  rw [Updates.update_iff scope bound]
  apply (Writes.written scope bound allowed).thenDo
  cases post <;> exact .done

end JsProof.JSCert.FlowBridge.Effects
