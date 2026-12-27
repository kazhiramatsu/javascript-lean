import Test262AsyncSpreadCopy

/-!
A partial target is suspended during operand evaluation. Every extra inner yield sends out the current input unchanged. Only the final resumption supplies a spread operand. The outer yield retains the fresh target identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread
open Values (Datum)

def advance (acc : Content) : List Part → Option Pause
  | [] => some ⟨.yielded,.reference 1 acc⟩
  | .put f :: rest => do
    let .record obj := acc | none
    advance (.record (obj.put f)) rest
  | .spread depth :: rest => some ⟨.suspended acc depth rest,undef⟩

def beginBody (lit : Literal) := advance lit.base lit.parts

def resume : Frame → Item → Option Pause
  | .yielded,_ => none
  | .suspended obj (n+1) rest,input => some ⟨.suspended obj n rest,input⟩
  | .suspended obj 0 rest,input => do advance (← spread obj input) rest

def resumeAll (p : Pause) : List Item → Option Pause
  | [] => some p
  | arg :: tail => do resumeAll (← resume p.frame arg) tail

def literalObject (id : Nat) (f : Field) := Item.reference id (.record (one f))
def literalArray (id : Nat) (xs : List Datum) := Item.reference id (.array xs)

theorem nested (acc : Content) (rest : List Part) (xs : List Item) (previous last : Item) :
    resumeAll ⟨.suspended acc xs.length rest, previous⟩ (xs ++ [last]) =
      (do advance (← spread acc last) rest) := by
  induction xs generalizing previous with
  | nil =>
    change (do resumeAll (← (do advance (← spread acc last) rest)) []) = _
    cases h : spread acc last with
    | none => rfl
    | some v =>
      change (do resumeAll (← advance v rest) []) = advance v rest
      cases advance v rest <;> rfl
  | cons x xs ih => exact ih x

theorem dense (xs : List Datum) (id : Nat) (args : List Item) :
    resumeAll ⟨.suspended (.array []) args.length [],undef⟩ (args ++ [literalArray id xs]) =
      some ⟨.yielded,literalArray 1 xs⟩ := by
  rw [nested,literalArray,spread_array,List.nil_append]
  rfl

theorem ordinary (initial middle final : Field) (args : List Item) :
    let lit : Literal := ⟨.record {},[.spread 0,.put middle,.spread args.length]⟩
    (do
      let p ← beginBody lit
      resumeAll p (literalObject 2 initial :: (args ++ [literalObject 4 final]))) =
      some ⟨.yielded,.reference 1 (.record (((one initial).put middle).put final))⟩ := by
  change (do
    let p ← resume (.suspended (.record {}) 0 [.put middle,.spread args.length])
      (literalObject 2 initial)
    resumeAll p (args ++ [literalObject 4 final])) = _
  rw [resume,literalObject,spread_one]
  change resumeAll ⟨.suspended (.record ((one initial).put middle)) args.length [],undef⟩
    (args ++ [literalObject 4 final]) = _
  rw [nested,literalObject,spread_one]
  rfl

theorem overwrite (a b c : Datum) :
    let out := ((one ⟨.x,a⟩).put ⟨.y,b⟩).put ⟨.y,c⟩
    out.get .x = some a ∧ out.get .y = some c ∧ out.order = [.x,.y] :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.AsyncSpread
