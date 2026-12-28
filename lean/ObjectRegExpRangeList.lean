import ObjectRegExpCapturedSpan

/-! Relate the selected, first successful matcher attempt to every
entry supplied to MakeMatchIndicesIndexPairArray. A missing final
group still contributes an element, with absence recorded explicitly. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTerminal
open RegExpCore
open RegExpIndices (Span)
open Values (Text Number)

def tailOK : Pattern → Bool
  | .group 1 _ | .times 0 (some 1) true (.group 1 _) => true
  | _ => false

theorem suffix (ok : tailOK p = true) : ∃ body opt, p = tail body opt := by
  unfold tailOK at ok
  split at ok
  · exact ⟨_,false,rfl⟩
  · exact ⟨_,true,rfl⟩
  · cases ok

def afterUnit : Pattern → Bool
  | .seq (.one _) p => tailOK p
  | _ => false

def accepted (p : Code) :=
  if p.captures = 0 then true
  else if p.captures = 1 then
    if tailOK p.pattern then true else afterUnit p.pattern
  else false

theorem layout {p : Code} (ok : accepted p = true) : Layout p := by
  unfold accepted at ok
  split at ok
  next zero => exact .none zero
  next =>
    split at ok
    next one =>
      split at ok
      next yes =>
        obtain ⟨_,_,shape⟩ := suffix yes
        exact .single one shape
      next =>
        unfold afterUnit at ok
        split at ok
        next c q form =>
          obtain ⟨_,_,shape⟩ := suffix ok
          subst q
          exact .afterUnit one form
        next => cases ok
    next => cases ok

def full (a : Hit) : Span := ⟨a.start.index,a.stop.index⟩
def ranges (p : Code) (a : Hit) :=
  some (full a) :: (if p.captures = 0 then [] else [portion a.stop])

theorem arity {p : Code} (valid : Layout p) (a : Hit) :
    (ranges p a).length = p.captures + 1 := by
  cases valid with
  | none n | single n _ | afterUnit n _ => rw [ranges,n];rfl

structure Derived (p : Code) (s : Text) (a : Hit) : Prop where
  size : (ranges p a).length = p.captures + 1
  whole : (full a).Valid s
  group : p.captures ≠ 0 → After a
  bounds : ∀ r, some r ∈ ranges p a → Span.Valid r s

theorem derived {p : Code} (valid : Layout p) (yes : p.Selected s n (some a)) :
    Derived p s a := by
  have last : a.stop.index ≤ s.length := bounded yes
  dsimp only [Code.Selected] at yes
  split at yes
  · have whole : (full a).Valid s := ⟨yes.bounds.2.1.bounded.1,last⟩
    have group := fun ne => RegExpTerminal.scanned valid ne yes
    refine ⟨arity valid _,whole,group,?_⟩
    intro r member
    rw [ranges] at member
    cases member with
    | head => exact whole
    | tail _ later =>
      split at later
      · cases later
      next one =>
        obtain ⟨x,_,index⟩ := group one
        have eq := List.mem_singleton.mp later
        rw [← eq] at index
        exact ⟨index.bounds.2.2.1,by rw [index.bounds.2.1];exact last⟩
  · cases yes

end JsProof.Objects.RegExpTerminal
