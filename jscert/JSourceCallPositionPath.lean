import JSourceCallPositionToken
import JSourceCallOrderPath

/-!
Count the actual tokens before an expression by its argument path.
Every earlier argument contributes the tokens of its entire tree and
a comma. No function text, address or evaluated argument is used as a key.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

open CallOrder (atPath root_path call_path leaf_path)

def skip : List Code → Nat → Tokens
  | _, 0 | [], _ => []
  | q :: args, n+1 => written q ++ .comma :: skip args n

def before (q : Code) : List Nat → Tokens
  | [] => []
  | i :: rest =>
    match q with
    | .input => []
    | .call p args =>
      head p.cmds ++ skip args i ++
        match args[i]? with
        | some child => before child rest
        | none => []

abbrev start (q : Code) (path : List Nat) := (before q path).length

theorem child_start (found : args[i]? = some child) (p : Package) (rest : List Nat) :
    start (.call p args) (i :: rest) =
      (head p.cmds).length + (skip args i).length + start child rest := by
  simp only [start,before,found,List.length_append]

theorem skip_segment (found : args[i]? = some child) :
    ∃ tail, emitArgs (surfaceArgs args) = skip args i ++ written child ++ tail := by
  induction args generalizing i with
  | nil => cases found
  | cons f args ih =>
    cases i with
    | zero =>
      cases found
      exact ⟨sep (surfaceArgs args) ++ emitArgs (surfaceArgs args),by
        rw [surfaceArgs,emitArgs,skip,List.nil_append]; rfl⟩
    | succ i =>
      have smaller : args[i]? = some child := found
      obtain ⟨tail,eq⟩ := ih smaller
      have comma : sep (surfaceArgs args) = [.comma] := by
        cases args with
        | nil => cases smaller
        | cons => rfl
      exact ⟨tail,by
        rw [surfaceArgs,emitArgs,comma,eq,skip]
        simp only [written,List.append_assoc,List.cons_append,List.nil_append]⟩

theorem segment (found : atPath q path = some child) :
    ∃ tail, written q = before q path ++ written child ++ tail := by
  induction path generalizing q with
  | nil =>
    rw [root_path] at found
    cases found
    exact ⟨[],by rw [before,List.nil_append,List.append_nil]⟩
  | cons i rest ih =>
    cases q with
    | input => cases found
    | call p args =>
      rw [call_path] at found
      obtain ⟨first,hit,more⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨left,earlier⟩ := skip_segment hit
      obtain ⟨right,deeper⟩ := ih more
      refine ⟨right ++ left,?_⟩
      change emit (surface (.call p args)) = _
      rw [surface,emit,earlier,deeper,before,hit]
      simp only [List.append_assoc]

theorem segment_bound (found : atPath q path = some child) :
    start q path + (written child).length ≤ (written q).length := by
  obtain ⟨tail,eq⟩ := segment found
  rw [eq,List.length_append,List.length_append]
  exact Nat.le_add_right _ _

theorem segment_token (found : atPath q path = some child)
    (hit : (written child)[i]? = some k) :
    (written q)[start q path + i]? = some k := by
  obtain ⟨tail,eq⟩ := segment found
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hit
  rw [eq,List.append_assoc,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left bound,hit]

theorem skip_lt (found : args[i]? = some child) (lt : i < j) :
    (skip args i).length + (written child).length < (skip args j).length := by
  induction args generalizing i j with
  | nil => cases found
  | cons q args ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        cases found
        simp only [skip,List.length_nil,List.length_append,List.length_cons]
        omega
      | succ i =>
        have h := ih (i := i) found (Nat.lt_of_succ_lt_succ lt)
        simp only [skip,List.length_append,List.length_cons]
        omega

theorem starts_injective (first : atPath q path = some child) (second : atPath q alt = some other)
    (equal : start q path = start q alt) : path = alt := by
  induction path generalizing q alt with
  | nil =>
    cases alt with
    | nil => rfl
    | cons j tail =>
      cases q with
      | input => cases second
      | call p args => simp [start,before,head] at equal
  | cons i rest ih =>
    cases q with
    | input => cases first
    | call p args =>
      cases alt with
      | nil => simp [start,before,head] at equal
      | cons j tail =>
        rw [call_path] at first second
        obtain ⟨u,one,left⟩ := Option.bind_eq_some_iff.mp first
        obtain ⟨v,two,right⟩ := Option.bind_eq_some_iff.mp second
        rw [child_start one,child_start two] at equal
        rcases Nat.lt_trichotomy i j with lt | rfl | gt
        · have earlier := skip_lt one lt
          have here := segment_bound left
          omega
        · have same := Option.some.inj (one.symm.trans two)
          subst v
          exact congrArg (List.cons i) (ih left right (Nat.add_left_cancel equal))
        · have earlier := skip_lt two gt
          have here := segment_bound right
          omega

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.child_start
#print axioms JsProof.JSCert.Source.CallPosition.skip_segment
#print axioms JsProof.JSCert.Source.CallPosition.segment
#print axioms JsProof.JSCert.Source.CallPosition.segment_bound
#print axioms JsProof.JSCert.Source.CallPosition.segment_token
#print axioms JsProof.JSCert.Source.CallPosition.skip_lt
#print axioms JsProof.JSCert.Source.CallPosition.starts_injective
