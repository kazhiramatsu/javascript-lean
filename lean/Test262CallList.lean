import Test262CallParse

/-! ArgumentListEvaluation for primitive terms and the built-in dense
array iterator. The iterator yields each primitive once and then reports
done. A missing binding stops evaluation before a call can be made. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentCalls
open Objects

inductive Event where
  | value (v : V) (tail : List V)
  | done

def pull : List V → Event
  | [] => .done
  | v :: tail => .value v tail

inductive Iteration : List V → List V → Prop where
  | done {xs} : pull xs = .done → Iteration xs []
  | next {xs v tail ys} : pull xs = .value v tail → Iteration tail ys → Iteration xs (v::ys)

def drain : List V → List V
  | [] => []
  | v::vs => v :: drain vs

theorem drain_iff {xs ys : List V} : drain xs = ys ↔ Iteration xs ys := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .done rfl
    | cons x xs ih => exact .next rfl ih
  · intro run
    induction run with
    | @done xs stop => cases xs <;> cases stop <;> rfl
    | @next xs v tail ys step _ ih =>
      cases xs with
      | nil => cases step
      | cons x xs =>
        cases step
        exact congrArg (List.cons v) ih

theorem Iteration.exact {xs ys : List V} (run : Iteration xs ys) : ys = xs := by
  rw [← drain_iff.mpr run]
  clear run
  induction xs with
  | nil => rfl
  | cons a more ih => rw [drain,ih]

theorem Iteration.first {v : V} {xs ys : List V} (run : Iteration (v::xs) ys)
    (small : (v::xs).length ≤ Arrays.maxLength) :
    (Arrays.build (some 0) (v::xs).length ((v::xs).map some)).own (Assign.indexKey 0) =
      ys.head?.map Descriptor.fresh := by
  have bound : ((v::xs).map some).length ≤ Arrays.maxLength := by rw [List.length_map]; exact small
  rw [Arrays.build_slot _ _ bound (show 0 < Arrays.maxLength by decide),run.exact]
  rfl

def evaluatePart (arr : Option (List V)) : Actual → Option (List V)
  | .single x => some [x]
  | .spread xs => some (drain xs)
  | .binding => arr.map drain

def evaluate (arr : Option (List V)) : List Actual → Option (List V)
  | [] => some []
  | x::xs => do
    let first ← evaluatePart arr x
    let rest ← evaluate arr xs
    return first ++ rest

inductive Supplied (arr : Option (List V)) : Actual → List V → Prop where
  | literal (v : V) : Supplied arr (.single v) [v]
  | inline {xs ys} : Iteration xs ys → Supplied arr (.spread xs) ys
  | named {xs ys} : arr = some xs → Iteration xs ys → Supplied arr .binding ys

inductive Evaluated (arr : Option (List V)) : List Actual → List V → Prop where
  | empty : Evaluated arr [] []
  | append {x xs ys zs} :
      Supplied arr x ys → Evaluated arr xs zs → Evaluated arr (x::xs) (ys ++ zs)

variable {arr : Option (List V)} {x : Actual} {terms : List Actual} {xs ys : List V}

theorem part_iff : evaluatePart arr x = some xs ↔ Supplied arr x xs := by
  constructor
  · intro ok
    cases x with
    | single v => cases ok; exact .literal v
    | spread vs => exact .inline (drain_iff.mp (Option.some.inj ok))
    | binding =>
      cases arr with
      | none => cases ok
      | some vs => exact .named rfl (drain_iff.mp (Option.some.inj ok))
  · intro supplied
    cases supplied with
    | literal => rfl
    | inline run => exact congrArg some (drain_iff.mpr run)
    | named found run => rw [found]; exact congrArg some (drain_iff.mpr run)

theorem evaluate_iff : evaluate arr terms = some xs ↔ Evaluated arr terms xs := by
  constructor
  · induction terms generalizing xs with
    | nil => intro ok; cases ok; exact .empty
    | cons x more ih =>
      intro ok
      rw [evaluate] at ok
      obtain ⟨vs,first,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨us,tail,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .append (part_iff.mp first) (ih tail)
  · intro run
    induction run with
    | empty => rfl
    | append first _ ih =>
      rw [evaluate]
      exact Assign.bind_some_iff.mpr ⟨_,part_iff.mpr first,Assign.bind_some_iff.mpr ⟨_,ih,rfl⟩⟩

theorem Evaluated.unique (left : Evaluated arr terms xs) (right : Evaluated arr terms ys) : xs = ys :=
  Option.some.inj ((evaluate_iff.mpr left).symm.trans (evaluate_iff.mpr right))

theorem spread_last (arr : Option (List V)) (vs : List V) :
    evaluate arr [.spread vs] = some vs := by
  rw [evaluate,evaluatePart,evaluate]
  have ident : drain vs = vs := (drain_iff.mp (show drain vs = drain vs from rfl)).exact
  rw [ident]
  exact congrArg some (List.append_nil _)

theorem binding_first {arr : Option (List V)} {tail : List Actual}
    (ok : Evaluated arr (.binding :: tail) xs) :
    ∃ vs rest, arr = some vs ∧ Evaluated arr tail rest ∧ xs = vs ++ rest := by
  cases ok with
  | append first more =>
    cases first with
    | named bound run =>
      exact ⟨_,_,bound,more,congrArg (fun items => items ++ _) run.exact⟩

end JsProof.Test262.ArgumentCalls
