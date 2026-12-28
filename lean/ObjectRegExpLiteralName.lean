import ObjectRegExpLine
import ObjectRegExpIdentifierFault

/-! At a direct eval Script's first token, find the lexical closing
slash before splitting off flags. The obstruction is a decoded but
inadmissible RegExpIdentifierName, not failure of a term parser. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLiteralName
open Values (Text)
open RegExpLine (scan scan_iff Walk)
open RegExpIdentifier (invalid rejected)

def token : Text → Option (Text × Text)
  | 47 :: rest => do
    let .slash flags := scan .first rest | none
    let body := rest.take (rest.length - (flags.length+1))
    if rest = body ++ 47 :: flags ∧ (flags = [] ∨ flags = [117]) ∧
        (RegExpIdentifier.prefixName body).isSome = true then some (body,flags)
    else none
  | _ => none

structure Token (s body flags : Text) : Prop where
  exact : s = 47 :: (body ++ 47 :: flags)
  closed : Walk .first (body ++ 47 :: flags) (.slash flags)
  mode : flags = [] ∨ flags = [117]
  group : ∃ raw, RegExpIdentifier.Starts body raw

theorem scanned (ok : token s = some (body,flags)) : Token s body flags := by
  unfold token at ok
  split at ok
  next rest =>
    split at ok
    next fs found =>
      dsimp only at ok
      split at ok
      next good =>
        cases ok
        obtain ⟨whole,mode,present⟩ := good
        refine ⟨congrArg (47 :: ·) whole,?_,mode,?_⟩
        · rw [← whole]
          exact scan_iff.mp found
        · cases h : RegExpIdentifier.prefixName _ with
          | none => rw [h] at present;cases present
          | some raw => exact ⟨raw,RegExpIdentifier.starts h⟩
      next => cases ok
    next => cases ok
  next => cases ok

def bad (s : Text) :=
  match token s with
  | some (body,f) => invalid body f
  | none => false

def Rejected (s : Text) :=
  ∃ body f, Token s body f ∧ RegExpIdentifier.Rejected body f

theorem faulty (ok : bad s = true) : Rejected s := by
  unfold bad at ok
  split at ok
  next body f eq => exact ⟨body,f,scanned eq,rejected ok⟩
  next => cases ok

theorem no_key (ok : bad s = true) :
    ∃ body f raw, Token s body f ∧ RegExpIdentifier.Starts body raw ∧
      ∀ key, RegExpIdentifier.decode true raw ≠ some key := by
  obtain ⟨body,f,hit,_,raw,_,start,_,_,impossible⟩ := faulty ok
  exact ⟨body,f,raw,hit,start,fun k eq => impossible k (RegExpIdentifier.decode_iff.mp eq)⟩

end JsProof.Objects.RegExpLiteralName
