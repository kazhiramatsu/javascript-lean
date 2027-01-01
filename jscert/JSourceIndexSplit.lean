import JSourceNumericGuard

/-! A proof for the actual well-founded String.splitOn used in the
decimal reader. An absent separator head leaves a single unmodified
component, including when the string contains multibyte characters. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Test262
set_option exponentiation.threshold 4096

local notation "RawPos" => String.Pos.Raw

private def width (cs : List Char) := (String.ofList cs).utf8ByteSize

private theorem widthCons (c : Char) (cs : List Char) :
    width (c :: cs) = c.utf8Size + width cs := by
  rw [width, String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton]
  rfl

private theorem character (xs : List Char) (c : Char) (ys : List Char) (p : RawPos) :
    String.Pos.Raw.utf8GetAux (xs ++ c :: ys) p ⟨p.byteIdx + width xs⟩ = c := by
  induction xs generalizing p with
  | nil => rw [List.nil_append,String.Pos.Raw.utf8GetAux,ite_eq_left (show p = ⟨p.byteIdx + width []⟩ from rfl)]
  | cons d ds ih =>
    have ne : p ≠ (⟨p.byteIdx + width (d :: ds)⟩ : RawPos) := by
      intro h
      have e := congrArg String.Pos.Raw.byteIdx h
      change p.byteIdx = p.byteIdx + width (d :: ds) at e
      rw [widthCons] at e
      have pos := d.utf8Size_pos
      omega
    rw [List.cons_append,String.Pos.Raw.utf8GetAux,ite_eq_right ne]
    rw [widthCons,← Nat.add_assoc,← String.Pos.Raw.byteIdx_add_char]
    exact ih _

private theorem extractLoop (cs : List Char) (p : RawPos) :
    String.Pos.Raw.extract.go₂ cs p ⟨p.byteIdx + width cs⟩ = cs := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    have ne : p ≠ (⟨p.byteIdx + width (c :: cs)⟩ : RawPos) := by
      intro h
      have e := congrArg String.Pos.Raw.byteIdx h
      change p.byteIdx = p.byteIdx + width (c :: cs) at e
      rw [widthCons] at e
      have pos := c.utf8Size_pos
      omega
    rw [String.Pos.Raw.extract.go₂,ite_eq_right ne,widthCons,← Nat.add_assoc,
      ← String.Pos.Raw.byteIdx_add_char, ih]

private theorem extractAll (s : String) :
    String.Pos.Raw.extract s 0 ⟨width s.toList⟩ = s := by
  conv => rhs; rw [←String.ofList_toList (s := s)]
  rw [String.Pos.Raw.extract]
  cases s.toList with
  | nil => rfl
  | cons c cs =>
    have positive : ¬ (0 : RawPos).byteIdx ≥ width (c :: cs) := by
      change ¬ 0 ≥ _
      rw [widthCons]
      have pos := c.utf8Size_pos
      omega
    rw [ite_eq_right positive,String.Pos.Raw.extract.go₁,ite_eq_left rfl]
    exact congrArg String.ofList (by simpa only [show (0 : RawPos).byteIdx = 0 from rfl,
      Nat.zero_add] using extractLoop (c :: cs) 0)

private theorem splitRest (s sep : String) (ys xs : List Char) (join : s.toList = xs ++ ys)
    (absent : String.Pos.Raw.get sep 0 ∉ ys) :
    s.splitOnAux sep 0 ⟨width xs⟩ 0 [] = [s] := by
  induction ys generalizing xs with
  | nil =>
    rw [List.append_nil] at join
    subst xs
    have done : String.Pos.Raw.atEnd s ⟨width s.toList⟩ := by
      rw [String.Pos.Raw.atEnd,decide_eq_true_eq]
      change width s.toList ≥ _
      rw [width,String.ofList_toList]
      exact Nat.le_refl _
    rw [String.splitOnAux,ite_eq_left done,extractAll]
    rfl
  | cons c cs ih =>
    have total : s.utf8ByteSize = width xs + width (c :: cs) := by
      conv => lhs; rw [←String.ofList_toList (s := s),join,String.ofList_append,
        String.utf8ByteSize_append]
      rfl
    have ne : c ≠ String.Pos.Raw.get sep 0 := fun eq => absent (eq ▸ List.mem_cons_self)
    have remaining : ¬ String.Pos.Raw.atEnd s ⟨width xs⟩ := by
      rw [String.Pos.Raw.atEnd,decide_eq_true_eq]
      change ¬ width xs ≥ _
      rw [total,widthCons]
      have pos := c.utf8Size_pos
      omega
    have first : String.Pos.Raw.get s ⟨width xs⟩ = c := by
      rw [String.Pos.Raw.get,join]
      simpa only [show (0 : RawPos).byteIdx = 0 from rfl,Nat.zero_add]
        using character xs c cs 0
    have step : String.Pos.Raw.next s ⟨width xs⟩ = ⟨width (xs ++ [c])⟩ := by
      rw [String.Pos.Raw.next,first]
      apply String.Pos.Raw.ext
      rw [String.Pos.Raw.byteIdx_add_char]
      change width xs + c.utf8Size = width (xs ++ [c])
      rw [width,width,String.ofList_append,String.utf8ByteSize_append,
        ← String.singleton_eq_ofList,String.utf8ByteSize_singleton]
    rw [String.splitOnAux,ite_eq_right remaining,first,ite_eq_right (by simpa using ne),
      String.Pos.Raw.unoffsetBy_zero,step]
    apply ih
    · simpa only [List.append_assoc,List.singleton_append] using join
    · exact fun h => absent (.tail _ h)

theorem NumberInput.unsplit {s sep : String} (absent : String.Pos.Raw.get sep 0 ∉ s.toList) :
    s.splitOn sep = [s] := by
  rw [String.splitOn]
  split
  · rfl
  · exact splitRest s sep s.toList [] rfl absent

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.NumberInput.unsplit
