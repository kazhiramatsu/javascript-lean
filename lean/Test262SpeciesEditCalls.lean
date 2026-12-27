import Test262SpeciesEditRead

/-! The receiver and every argument are resolved before entering the
method algorithm. Arguments are side-effect-free apart from allocation.
Borrowing a method also permits a plain array-like receiver. In that case
a revoked proxy can reach the actual method and fail inside it. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesEdits
open Objects

def arguments (h : Realm) : List Initializer → Option (List V × Realm)
  | [] => some ([],h)
  | a :: more => do
    let (v,t) ← a.eval h
    let (vs,u) ← arguments t more
    return (v :: vs,u)

inductive Arguments : Realm → List Initializer → List V → Realm → Prop where
  | empty : Arguments h [] [] h
  | next {a : Initializer} : a.eval h = some (v,t) → Arguments t as vs u → Arguments h (a :: as) (v :: vs) u

variable {h t u : Realm} {args : List Initializer} {xs : List V} {id : ObjectId}

theorem arguments_iff : arguments h args = some (xs,t) ↔ Arguments h args xs t := by
  induction args generalizing h xs with
  | nil => exact ⟨fun eq => by cases eq;exact .empty,fun ok => by cases ok;rfl⟩
  | cons a more ih =>
    constructor
    · intro ok
      obtain ⟨⟨v,next⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨vs,last⟩,after,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact .next first (ih.mp after)
    · intro ok
      cases ok with
      | next first after =>
        exact Assign.bind_some_iff.mpr ⟨_,first,Assign.bind_some_iff.mpr ⟨_,ih.mpr after,rfl⟩⟩

def available (h : Realm) (id : ObjectId) (borrowed : Bool) : Bool :=
  match SpeciesScripts.resolve h id with
  | none => false
  | some none => borrowed
  | some (some i) =>
    h.extra.arrays.contains i ||
      (borrowed && (h.node i).any (fun o => o.prototype == some ArrayScripts.objectProto))

theorem revoked_access (off : SpeciesScripts.resolve h id = some none) (borrowed : Bool) :
    available h id borrowed = borrowed := by rw [available,off]

def Call.run (h : Realm) (c : Call) : Option (Outcome State V) := do
  let i ← c.receiver.resolve h
  guard (available h i c.borrowed)
  let (values,start) ← SpeciesEdits.arguments h c.arguments
  invoke SpeciesScripts.species start i values c.method

def Called (h : Realm) (c : Call) (out : Outcome State V) : Prop :=
  Installed c.method ∧ ∃ i values start, c.receiver.resolve h = some i ∧
    available h i c.borrowed = true ∧ Arguments h c.arguments values start ∧
    Executes SpeciesScripts.species start i values c.method out

variable {out : Outcome State V} {c : Call}

theorem call_iff : c.run h = some out ↔ Called h c out := by
  constructor
  · intro ok
    obtain ⟨i,receiver,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨values,start⟩,args,ran⟩ := Assign.bind_some_iff.mp rest
    have yes : available h i c.borrowed = true := by
      cases supported : available h i c.borrowed with
      | true => rfl
      | false =>
        rw [Call.run,receiver] at ok
        dsimp only [Bind.bind,Option.bind] at ok
        rw [supported] at ok
        cases ok
    exact ⟨installed _,i,values,start,receiver,yes,arguments_iff.mp args,invoke_iff.mp ran⟩
  · rintro ⟨_,i,values,start,receiver,yes,args,ran⟩
    rw [Call.run,receiver]
    dsimp only [Bind.bind,Option.bind]
    rw [yes,arguments_iff.mpr args]
    exact invoke_iff.mpr ran

theorem Called.unique {a b : Outcome State V} (one : Called h c a) (two : Called h c b) : a = b :=
  Option.some.inj ((call_iff.mpr one).symm.trans (call_iff.mpr two))

end JsProof.Test262.SpeciesEdits
