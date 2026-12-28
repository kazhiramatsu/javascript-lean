import Test262ThrowAliasObject

/-!
Each trial updates myObj.i, throws myObj and may update i through the handler parameter. The subsequent guard reads through myObj again. Proofs expose both ordinary descriptor operations and the intervening completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowAlias
open GeneratorMeta (unpack repack)

structure Row where
  assigned : Nat
  change : Option Nat
  expected : Nat
  deriving Lean.ToExpr

def put (n : Nat) (h : World) : Option World := do
  let (.normal true,t) ← Objects.set invoke h 1 (field "i") (num n) (.object 1) 1 | none
  pure t

def Put (n : Nat) (h t : World) : Prop :=
  Objects.Set invoke h 1 (field "i") (num n) (.object 1) 1 (.normal true,t)

theorem put_iff {n h t} : put n h = some t ↔ Put n h t := by
  unfold Put
  rw [Objects.set_iff,put]
  constructor
  · intro h
    obtain ⟨⟨status,w⟩,ran,h⟩ := unpack h
    cases status with
    | normal written =>
      cases written with
      | true => cases h;exact ran
      | false => cases h
    | _ => cases h
  · intro h
    exact repack h rfl

def update : Option Nat → TryFlow.Handler World Objects.Value
  | none => fun _ => TryFlow.empty
  | some n => TryFlow.replace invoke (field "i") (num n)

def handling (change : Option Nat) (h : World) : Option World := do
  let (.normal _,t) ← TryFlow.catcher 1 (update change) h | none
  pure t

inductive Handling : Option Nat → World → World → Prop
  | empty : Handling none h h
  | write : Put n h t → Handling (some n) h t

theorem handling_iff {change h t} : handling change h = some t ↔ Handling change h t := by
  cases change with
  | none =>
    rw [handling,update,TryFlow.empty_ref]
    constructor
    · intro eq;cases eq;exact .empty
    · intro ok;cases ok;rfl
  | some n =>
    constructor
    · intro ok
      unfold handling at ok
      obtain ⟨⟨exit,w⟩,hit,ok⟩ := unpack ok
      obtain ⟨r,ran,eq⟩ := TryFlow.catcher_iff.mp hit
      rw [update,TryFlow.replace] at ran
      obtain ⟨⟨status,u⟩,write,ran⟩ := unpack ran
      cases status with
      | normal yes =>
        cases yes with
        | true =>
          cases ran
          cases eq
          cases ok
          exact .write (Objects.set_iff.mpr write)
        | false => cases ran
      | _ => cases ran
    · intro ok
      cases ok with
      | write hit =>
        rw [handling,update,TryFlow.replace_iff.mpr hit]
        rfl

theorem handling_effect {change h t} (ok : Handling change h t) :
    TryFlow.catcher 1 (update change) h =
      some (.normal (some ((change.map num).getD .undef)),t) := by
  cases ok with
  | empty => exact TryFlow.empty_ref _ _
  | write hit => exact TryFlow.replace_iff.mpr hit

def Row.run (r : Row) (h : World) : Option World := do
  let u ← put r.assigned h
  let v ← handling r.change u
  let (.normal got,t) ← Objects.get invoke v 1 (field "i") (.object 1) 1 | none
  guard (got = num r.expected)
  pure t

def Row.Proved (r : Row) (h t : World) : Prop :=
  ∃ u v, Put r.assigned h u ∧ Handling r.change u v ∧
    Objects.Get invoke v 1 (field "i") (.object 1) 1 (.normal (num r.expected),t)

theorem row_iff {r : Row} {h t} : r.run h = some t ↔ r.Proved h t := by
  rw [Row.run]
  constructor
  · intro ok
    obtain ⟨u,a,ok⟩ := unpack ok
    obtain ⟨v,b,ok⟩ := unpack ok
    obtain ⟨⟨status,w⟩,hit,ok⟩ := unpack ok
    cases status with
    | normal got =>
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      unfold guard at same
      split at same
      · rename_i eq
        rw [eq] at hit
        exact ⟨u,v,put_iff.mp a,handling_iff.mp b,Objects.get_iff.mpr hit⟩
      · cases same
    | _ => cases ok
  · rintro ⟨u,v,a,b,hit⟩
    refine repack (put_iff.mpr a) (repack (handling_iff.mpr b)
      (repack (Objects.get_iff.mp hit) ?_))
    refine repack (x := ()) ?_ rfl
    unfold guard
    rw [ite_eq_left rfl];rfl

inductive Rows : List Row → World → World → Prop
  | nil : Rows [] h h
  | cons : Row.Proved r h u → Rows rs u t → Rows (r :: rs) h t

def rows : List Row → World → Option World
  | [],h => some h
  | r :: rs,h => do
    let u ← r.run h
    rows rs u

theorem rows_iff {rs h t} : rows rs h = some t ↔ Rows rs h t := by
  constructor
  · induction rs generalizing h with
    | nil => intro h;cases h;exact .nil
    | cons r rs ih =>
      rw [rows]
      intro ok
      obtain ⟨u,h,ok⟩ := unpack ok
      exact .cons (row_iff.mp h) (ih ok)
  · intro ok
    induction ok with
    | nil => rfl
    | cons h _ ih => rw [rows];exact repack (row_iff.mpr h) ih

end JsProof.Test262.ThrowAlias
