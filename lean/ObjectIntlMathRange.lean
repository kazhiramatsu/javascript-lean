import ObjectIntlMathValue

/-!
ECMA-402 (2026) §§16.3.4–5, 16.5.19, 17.3.4 and 17.5.4. After the receiver and undefined checks, both conversions run in order. Only a normally returned not-a-number triggers the final RangeError. No endpoint ordering test precedes the successful continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.MathRange
inductive Method where
  | text | parts | plural
  deriving DecidableEq,Repr,Lean.ToExpr

def Method.base : Method → Endpoints.Method
  | .text => .number
  | .parts => .numberParts
  | .plural => .plural

structure Pair where
  left : Amount
  right : Amount
  deriving Repr,DecidableEq,Lean.ToExpr

variable {S A : Type}

abbrev Next (S A : Type) := Pair → Heap S → Option (Outcome S A)

def error (p : ObjectId) (h : Heap S) : Option (Outcome S A) :=
  some (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some p}).2)

def finish (p : ObjectId) (k : Next S A) (x y : Amount) (h : Heap S) :=
  if x.bad || y.bad then error p h else k ⟨x,y⟩ h

def normalize (ops : Strings.Ops S) (p : ObjectId) (h : Heap S) (x y : Value)
    (k : Next S A) :=
  if Endpoints.missing x y then some (.typeError,h)
  else Outcome.after (convert ops h x) fun a t =>
    Outcome.after (convert ops t y) fun b u => finish p k a b u

def run (m : Method) (slots : Slots) (ops : Strings.Ops S) (p : ObjectId) (h : Heap S)
    (self x y : Value) (k : Next S A) :=
  enter slots m.base.service.name self [x,y] h fun _ vs t =>
    normalize ops p t (Endpoints.pair vs).1 (Endpoints.pair vs).2 k

variable {ops : Strings.Ops S} {h t u : Heap S} {x y : Value} {a b : Amount}
    {slots : Slots} {i : ObjectId} {m : Method}

theorem branded (ready : slots i m.base.service.name = true) (p : ObjectId) (k : Next S A) :
    run m slots ops p h (.object i) x y k = normalize ops p h x y k := by
  rw [run,accepts ready]; rfl

theorem missing (ready : slots i m.base.service.name = true)
    (absent : x = Value.undef ∨ y = Value.undef) (p : ObjectId) (k : Next S A) :
    run m slots ops p h (.object i) x y k = some (.typeError,h) := by
  rw [branded ready,normalize,Endpoints.missing,decide_eq_true absent];rfl

theorem afterLeft (ready : slots i m.base.service.name = true)
    (given : Endpoints.missing x y = false) (left : Converted ops h x (.normal a,t))
    (p : ObjectId) (k : Next S A) :
    run m slots ops p h (.object i) x y k =
      Outcome.after (convert ops t y) (fun b u => finish p k a b u) := by
  rw [branded ready,normalize,given,ite_eq_right (by decide : false ≠ true),convert_iff.mpr left]
  rfl

theorem right_precedes (ready : slots i m.base.service.name = true)
    (given : Endpoints.missing x y = false) (left : Converted ops h x (.normal .nan,t))
    (right : Converted ops t y (.throwValue v,u)) (p : ObjectId) (k : Next S A) :
    run m slots ops p h (.object i) x y k = some (.throwValue v,u) := by
  rw [afterLeft ready given left,convert_iff.mpr right];rfl

theorem normalized (ready : slots i m.base.service.name = true)
    (given : Endpoints.missing x y = false) (left : Converted ops h x (.normal a,t))
    (right : Converted ops t y (.normal b,u)) (p : ObjectId) (k : Next S A) :
    run m slots ops p h (.object i) x y k = finish p k a b u := by
  rw [afterLeft ready given left,convert_iff.mpr right];rfl

def Accepted (m : Method) (slots : Slots) (ops : Strings.Ops S) (h : Heap S)
    (i : ObjectId) (x y : Value) (a b : Amount) (u : Heap S) : Prop :=
  ∀ (A : Type) (p : ObjectId) (k : Next S A),
    run m slots ops p h (.object i) x y k = k ⟨a,b⟩ u

theorem accepted_iff (ready : slots i m.base.service.name = true)
    (given : Endpoints.missing x y = false) (left : Converted ops h x (.normal a,t))
    (right : Converted ops t y (.normal b,u)) :
    Accepted m slots ops h i x y a b u ↔ (a.bad || b.bad) = false := by
  constructor
  · intro yes
    have eq := yes Unit 0 (fun _ _ => none)
    rw [normalized ready given left right,finish] at eq
    cases bad : a.bad || b.bad with
    | false => rfl
    | true => rw [bad] at eq;cases eq
  · intro good A p k
    rw [normalized ready given left right,finish,good];rfl

theorem range_error (ready : slots i m.base.service.name = true)
    (given : Endpoints.missing x y = false) (left : Converted ops h x (.normal a,t))
    (right : Converted ops t y (.normal b,u)) (bad : (a.bad || b.bad) = true)
    (p : ObjectId) (k : Next S A) :
    run m slots ops p h (.object i) x y k = error p u ∧
      u.node u.nodes.length = none ∧
      (u.allocate {prototype:=some p}).2.node u.nodes.length = some {prototype:=some p} := by
  rw [normalized ready given left right,finish,bad]
  exact ⟨rfl,Endpoints.fresh p u⟩

end JsProof.Objects.Intl.MathRange
