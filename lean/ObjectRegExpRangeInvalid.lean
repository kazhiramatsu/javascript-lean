import ObjectRegExpRangeEndpoint

/-! Entire Script consisting of one regexp literal and no flags
other than u. The positive character class has exactly one range.
A leading unescaped caret would change the grammar and is excluded. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpRangeInvalid
open Values (Text)
open RegExpCore (Member)

def printable (s : Text) := s.all fun u => 32 ≤ u && u < 127

def atomPair (body : Text) : Option (Endpoint × Endpoint) := do
  guard (!(body.head? == some 94))
  let (a,45::tail) ← decode body | none
  let (b,[93,47,117]) ← decode tail | none
  return (a,b)

def parse (s : Text) : Option (Endpoint × Endpoint) := do
  guard (printable s)
  let 47::91::body := s | none
  atomPair body

def Range (s : Text) (a b : Endpoint) :=
  printable s = true ∧ ∃ body tail, s = 47::91::body ∧ (!(body.head? == some 94)) = true ∧
    RegExpCharacter.item true body = some (a.member,45::tail) ∧
    RegExpCharacter.item true tail = some (b.member,[93,47,117])

theorem guarded {p : Bool} (ok : guard (p = true) = some x) : p = true := by
  cases p <;> first | rfl | cases ok

theorem parsed : parse s = some (a,b) ↔ Range s a b := by
  constructor
  · intro ok
    obtain ⟨_,valid,next⟩ := Objects.Assign.bind_some_iff.mp ok
    split at next
    next =>
      obtain ⟨_,positive,nextA⟩ := Objects.Assign.bind_some_iff.mp next
      obtain ⟨_,first,nextB⟩ := Objects.Assign.bind_some_iff.mp nextA
      split at nextB
      next =>
        obtain ⟨_,second,last⟩ := Objects.Assign.bind_some_iff.mp nextB
        split at last
        next =>
          cases last
          exact ⟨guarded valid,_,_,rfl,guarded positive,
            decoded.mp first,decoded.mp second⟩
        next => cases last
      next => cases nextB
    next => cases next
  · rintro ⟨ascii,body,tail,rfl,positive,first,second⟩
    unfold parse
    rw [ascii]
    have openOK : guard ((!(body.head? == some 94)) = true) = some () := by rw [positive];rfl
    change atomPair body = _
    exact Objects.Assign.bind_some_iff.mpr ⟨_,openOK,
      Objects.Assign.bind_some_iff.mpr ⟨_,decoded.mpr first,
      Objects.Assign.bind_some_iff.mpr ⟨_,decoded.mpr second,rfl⟩⟩⟩

def rejects (s : Text) := (parse s).any fun pair => invalid pair.1 pair.2

def Rejected (s : Text) := ∃ a b, Range s a b ∧ Error a b

theorem rejected : rejects s = true ↔ Rejected s := by
  constructor
  · intro ok
    unfold rejects at ok
    cases hit : parse s with
    | none => rw [hit] at ok;cases ok
    | some pair =>
      obtain ⟨a,b⟩ := pair
      rw [hit] at ok
      exact ⟨_,_,parsed.mp hit,invalid_iff.mp ok⟩
  · rintro ⟨a,b,range,reason⟩
    rw [rejects,parsed.mpr range]
    exact invalid_iff.mpr reason

end JsProof.Objects.RegExpRangeInvalid
