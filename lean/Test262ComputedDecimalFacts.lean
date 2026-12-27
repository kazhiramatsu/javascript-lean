import Test262ComputedDecimal

/-!
Every source decimal is accounted for exactly once. Its replacement
preserves the line marker, is in a checked key position and denotes
the original rounded Number. Different spellings that round to one
Number agree on their string key.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.DecimalKeys
open Values Objects

theorem Compiled.length {prior ts out} (ok : Compiled prior ts out) :
    out.length = ts.length := by
  induction ok with
  | done => rfl
  | plain _ ih | decimal _ _ _ ih => rw [List.length_cons,List.length_cons,ih]

theorem Compiled.at_decimal {before pre d line post out}
    (ok : Compiled before (pre ++ .decimal d line :: post) out) :
    ∃ left right key pos, out = left ++ ⟨.text key,line⟩ :: right ∧
      left.length = pre.length ∧ place (left.reverse ++ before) post = some pos ∧
      d.Denotes key ∧ Compiled (⟨.text key,line⟩ :: (left.reverse ++ before)) post right := by
  induction pre generalizing before out with
  | nil =>
    cases ok with
    | decimal check name more =>
      exact ⟨[],_,_,_,rfl,rfl,check,name,more⟩
  | cons first tail ih =>
    rw [List.cons_append] at ok
    cases ok with
    | @plain t _ _ _ more =>
      obtain ⟨left,right,key,pos,rfl,size,check,name,rest⟩ := ih more
      refine ⟨t::left,right,key,pos,rfl,?_,?_,name,?_⟩
      · rw [List.length_cons,List.length_cons,size]
      · rw [List.reverse_cons,List.append_assoc]
        exact check
      · rw [List.reverse_cons,List.append_assoc]
        exact rest
    | @decimal _ _ _ _ key' line' _ _ _ more =>
      obtain ⟨left,right,key,pos,rfl,size,check,name,rest⟩ := ih more
      refine ⟨⟨.text key',line'⟩::left,right,key,pos,rfl,?_,?_,name,?_⟩
      · rw [List.length_cons,List.length_cons,size]
      · rw [List.reverse_cons,List.append_assoc]
        exact check
      · rw [List.reverse_cons,List.append_assoc]
        exact rest

theorem Fixed.rendered {d : Fixed} {n key} (number : d.value = some n)
    (converted : d.key = some key) : NumberText.render n = some key := by
  rw [Fixed.key,number] at converted
  change (NumberText.render n >>= fun rendered =>
    if WithComputed.safeKey rendered then some rendered else none) = some key at converted
  obtain ⟨text,yes,converted⟩ := splitBind converted
  split at converted
  · cases converted; exact yes
  · cases converted

theorem same_number {d e : Fixed} {n a b} (left : d.value = some n) (right : e.value = some n)
    (ka : d.key = some a) (kb : e.key = some b) : a = b :=
  Option.some.inj ((Fixed.rendered left ka).symm.trans (Fixed.rendered right kb))

theorem same_text {d e : Fixed} {m n text} (left : d.value = some m) (right : e.value = some n)
    (ka : d.key = some text) (kb : e.key = some text) :
    NumberText.canonical m = NumberText.canonical n :=
  NumberText.injective_up_to_zero (Fixed.rendered left ka) (Fixed.rendered right kb)
end JsProof.Test262.Classes.DecimalKeys
