import Test262StringSubstrReference

/-! Kernel replay in bounded steps. The generated list itself is not
trusted input. Certificates for each signed seed imply the original
single check, including the shape, ordering and size of the list. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSubstrReference
open Values (Number)
open Objects.Strings.Substr.Reference (limit)
open StringSubstrGrid (Each acceptable generate integers half shift)

def row (x : Number) : Bool :=
  acceptable x && match ObjectBox.numeric false x half with
    | none => false
    | some y => acceptable y

inductive Accepted : List Nat → Prop where
  | nil : Accepted []
  | cons : row (Number.ofNat n) = true → row (Number.ofNat n).negate = true →
      Accepted ns → Accepted (n :: ns)

def Rows (xs : List Number) := Each (fun x => row x = true) xs
def Ready (xs : List Number) := Each (fun x => acceptable x = true) xs

theorem append {P : Number → Prop} (left : Each P xs) (right : Each P ys) :
    Each P (xs ++ ys) := by
  induction left with
  | done => exact right
  | cons first _ ih => exact .cons first ih

theorem Accepted.signed (h : Accepted seeds) : Rows (integers seeds) := by
  suffices Rows (seeds.map Number.ofNat) ∧
      Rows ((seeds.map Number.ofNat).map Number.negate) from append this.1 this.2
  induction h with
  | nil => exact ⟨.done,.done⟩
  | cons pos neg _ ih => exact ⟨.cons pos ih.1,.cons neg ih.2⟩

theorem shifted_rows (h : Rows xs) :
    ∃ ys, shift xs = some ys ∧ Ready xs ∧ Ready ys := by
  induction h with
  | done => exact ⟨[],rfl,.done,.done⟩
  | @cons x xs first _ ih =>
    obtain ⟨ys,tail,as,bs⟩ := ih
    obtain ⟨base,moved⟩ := (Bool.and_eq_true ..).mp first
    cases hit : ObjectBox.numeric false x half with
    | none => rw [hit] at moved; cases moved
    | some y =>
      rw [hit] at moved
      refine ⟨y :: ys,?_,.cons base as,.cons moved bs⟩
      rw [shift,hit]
      exact congrArg (fun opt : Option (List Number) => opt.bind (fun zs => some (y :: zs))) tail

theorem ready_constants : Ready [.negInfinity,.posInfinity,.nan] :=
  .cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .done))

theorem ready_check (h : Ready xs) : xs.all acceptable = true := by
  induction h with
  | done => rfl
  | cons first _ ih => rw [List.all_cons,Bool.and_eq_true]; exact ⟨first,ih⟩

def shape (p : Program) :=
  !p.seeds.isEmpty && !p.strings.isEmpty &&
    decide (p.strings.length < 4294967296) &&
    p.seeds.all (fun n => decide (n ≤ limit)) &&
    p.strings.all StringSubstrGrid.eligible && p.message.safe &&
    decide ((p.seeds.length+p.seeds.length) + (p.seeds.length+p.seeds.length) + 3 + 1 <
      4294967296)

theorem check_batch {p : Program} (valid : shape p = true) (rows : Accepted p.seeds) :
    check p = true := by
  obtain ⟨ys,ran,base,more⟩ := shifted_rows rows.signed
  have hit : generate p.seeds =
      some (integers p.seeds ++ ys ++ [.negInfinity,.posInfinity,.nan]) := by
    exact congrArg (fun opt : Option (List Number) => opt.bind (fun zs =>
      some (integers p.seeds ++ zs ++ [.negInfinity,.posInfinity,.nan]))) ran
  obtain ⟨_,_,_,count⟩ := StringSubstrGrid.generated hit
  obtain ⟨basic,small⟩ := (Bool.and_eq_true ..).mp valid
  rw [check,Bool.and_eq_true,hit]
  refine ⟨basic,(Bool.and_eq_true ..).mpr ⟨?_,ready_check (append (append base more)
      ready_constants)⟩⟩
  rw [count]
  exact small

end JsProof.Test262.StringSubstrReference
