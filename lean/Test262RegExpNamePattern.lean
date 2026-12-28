import Test262RegExpLabel
import ObjectRegExpIdentifierFault

/-! A single named capture of one literal unit or a dot. The name
is decoded in both modes. Its UTF-16 key drives allocation of the
result dictionary. Only the body changes alphabet in Unicode mode. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNamePattern
open Objects
open Values (Text)
open Objects.RegExpIdentifier (decode Denotes before before_exact)
open RegExpLabel (single)

def group : Text → Option (Text × RegExpCore.Pattern)
  | 40 :: 63 :: 60 :: input => do
    let (name,tail) ← before input
    let [unit,41] := tail | none
    return (← decode true name,← single unit)
  | _ => none

def Parsed (s key : Text) (p : RegExpCore.Pattern) :=
  ∃ raw unit, s = 40 :: 63 :: 60 :: (raw ++ [62,unit,41]) ∧ 62 ∉ raw ∧
    Denotes true raw key ∧ single unit = some p

theorem parsed (ok : group s = some (key,body)) : Parsed s key body := by
  unfold group at ok
  split at ok
  next input =>
    obtain ⟨⟨raw,tail⟩,found,later⟩ := Assign.bind_some_iff.mp ok
    dsimp only at later
    split at later
    next unit =>
      obtain ⟨spell,closed⟩ := before_exact found
      obtain ⟨_,name,endName⟩ := Assign.bind_some_iff.mp later
      obtain ⟨_,pattern,last⟩ := Assign.bind_some_iff.mp endName
      cases last
      rw [spell]
      exact ⟨raw,unit,rfl,closed,RegExpIdentifier.decode_iff.mp name,pattern⟩
    next => cases later
  next => cases ok

def alphabet : Text → Option Bool
  | [] => some false
  | [117] => some true
  | _ => none

def compile (s f : Text) : Option RegExpNames.Program := do
  let mode ← alphabet f
  let (key,p) ← group s
  return ⟨.group 1 p,[some key],false,mode⟩

theorem compiled (ok : compile s f = some p) :
    f = (if p.unicode then [117] else []) ∧ p.global = false ∧ p.code.captures = 1 ∧
    ∃ k body, Parsed s k body ∧ p.body = .group 1 body ∧ p.names = [some k] := by
  obtain ⟨mode,flags,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨k,body⟩,read,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  refine ⟨?_,rfl,rfl,k,body,parsed read,rfl,rfl⟩
  unfold alphabet at flags
  split at flags <;> cases flags <;> rfl

end JsProof.Test262.RegExpNamePattern
