import ObjectRegExpBadFixed
import ObjectRegExpRangeInvalid

/-! Recognize a full eval Script containing one /u literal. An
optional preceding four-digit escape is complete in its own right.
The trailing fixed escape ends at ] or at the end of the pattern.
Valid four-digit payloads also parse, but do not justify a throw. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpBadFixed
open Values (Text)
open RegExpIdentifier (fixed)

structure Candidate where
  bracket : Bool
  prior : Text
  payload : Text

def Candidate.spelling (x : Candidate) : Text :=
  let openPart := if x.bracket then [47,91] else [47]
  let closePart := if x.bracket then [93,47,117] else [47,117]
  let first := if x.prior.isEmpty then [] else [92,117] ++ x.prior
  openPart ++ first ++ [92,117] ++ x.payload ++ closePart

def Candidate.legal (x : Candidate) : Bool :=
  (x.prior.isEmpty || four x.prior) && shape x.payload

def guess (s : Text) : Option Candidate := do
  let 47::body := s | none
  let bracket := body.head? == some 91
  let 92::117::u := (if bracket then body.drop 1 else body) | none
  let (prior,v) := match u with
    | a::b::c::d::92::117::rest => ([a,b,c,d],rest)
    | _ => ([],u)
  return ⟨bracket,prior,v.take (v.length - (if bracket then 3 else 2))⟩

def parse (s : Text) : Option Candidate := do
  let x ← guess s
  guard (x.legal && decide (s = x.spelling))
  return x

structure Script (s : Text) (x : Candidate) : Prop where
  syntaxForm : s = x.spelling
  leading : (x.prior.isEmpty || four x.prior) = true
  payload : x.payload.all candidate = true
  bound : x.payload.length ≤ 4

theorem parsed (ok : parse s = some x) : Script s x := by
  obtain ⟨_,_,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,accepted,done⟩ := Assign.bind_some_iff.mp b
  cases done
  obtain ⟨legal,equal⟩ := Bool.and_eq_true_iff.mp (RegExpRangeInvalid.guarded accepted)
  obtain ⟨prev,digits⟩ := Bool.and_eq_true_iff.mp legal
  obtain ⟨valid,limit⟩ := Bool.and_eq_true_iff.mp digits
  exact ⟨of_decide_eq_true equal,prev,valid,of_decide_eq_true limit⟩

def rejects (s : Text) := (parse s).any fun x => !four x.payload

def Rejected (s : Text) := ∃ x, parse s = some x ∧ Script s x ∧ Defect x.payload

theorem rejected : rejects s = true ↔ Rejected s := by
  constructor
  · intro ok
    unfold rejects at ok
    cases hit : parse s with
    | none => rw [hit] at ok;cases ok
    | some x =>
      rw [hit] at ok
      have spec := parsed hit
      have bad : four x.payload = false := by
        change (!four x.payload) = true at ok
        cases good : four x.payload <;> first | rfl | rw [good] at ok;cases ok
      exact ⟨_,hit,spec,(reason spec.bound).mp bad⟩
  · rintro ⟨x,hit,spec,err⟩
    rw [rejects,hit]
    change (!four x.payload) = true
    rw [(reason spec.bound).mpr err]
    rfl

end JsProof.Objects.RegExpBadFixed
