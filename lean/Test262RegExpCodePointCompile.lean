import Test262RegExpCodePointTerm

/-! Full Unicode consumes decoded positions. An independent
one-character fold fragment uses the existing canonicalization
proof, including legacy i versus Unicode iu. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCodePoint
open Objects
open Values (Text)
open RegExpFault (ascii exact_input)
open RegExpContext.Syntax (flags)

inductive Rule where
  | full (code : RegExpCore.Code)
  | folding (literal : RegExpFold.Literal)

def foldable : Text → Bool
  | [92,117,a,b,c,d] => (RegExpIdentifier.fixed [a,b,c,d]).isSome
  | _ => false

def compile (s opts : Text) : Option Rule := do
  let fs ← ascii opts
  if flags (bytes "guys") fs && fs.contains 'u' && RegExpUnicode.checked s &&
      decide (0 < s.length ∧ s.length ≤ 512) then
    let p ← expression (fs.contains 's') .empty s.length s
    return .full ⟨p,0,fs.contains 'g',fs.contains 'y',false⟩
  else if flags (bytes "iu") fs && fs.contains 'i' && foldable s then
    return .folding (← RegExpFold.compile ⟨s,some opts⟩)
  else none

theorem full (ok : compile body opts = some (.full p)) :
    ∃ fs, fs.map Char.toNat = opts ∧ flags (bytes "guys") fs = true ∧
      fs.contains 'u' = true ∧ Text.Valid body ∧ 0 < body.length ∧ body.length ≤ 512 ∧
      ∃ expr, Terms (fs.contains 's') body .empty expr ∧
        p = ⟨expr,0,fs.contains 'g',fs.contains 'y',false⟩ := by
  obtain ⟨fs,ascii,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next good =>
    obtain ⟨e,parsed,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    obtain ⟨path,size⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨valid,text⟩ := Bool.and_eq_true_iff.mp path
    obtain ⟨checked,u⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨lo,hi⟩ := of_decide_eq_true size
    exact ⟨fs,(exact_input ascii).1,checked,u,RegExpUnicode.valid text,lo,hi,e,terms parsed,rfl⟩
  next =>
    split at rest
    next =>
      obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp rest
      cases done
    next => cases rest

theorem folding (ok : compile body opts = some (.folding q)) :
    foldable body = true ∧ RegExpFold.Decoded ⟨body,some opts⟩ q := by
  obtain ⟨fs,_,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp rest
    cases done
  next =>
    split at rest
    next good =>
      obtain ⟨_,made,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact ⟨(Bool.and_eq_true_iff.mp good).2,RegExpFold.decoded made⟩
    next => cases rest

end JsProof.Test262.RegExpCodePoint
