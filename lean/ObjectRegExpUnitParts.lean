import ObjectRegExpCharacterSet
import ObjectAssign

/-! Legacy non-Unicode CharacterEscape consumes exactly one fixed
four-digit escape. Adjacent escapes and raw pairs never coalesce here.
The narrow set grammar admits positive classes of separate literals. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpUnitParts
open Values (Text)
open RegExpCore (Class Member Pattern)

def plain (c : Nat) :=
  c < 65536 && ![10,13,0x2028,0x2029,36,40,41,42,43,45,46,47,63,91,92,93,94,123,124,125].contains c

def read : Text → Option (Nat × Text)
  | 92::117::cs => RegExpIdentifier.fixed cs
  | c::cs => if plain c then some (c,cs) else none
  | [] => none

inductive Read : Text → Nat → Text → Prop where
  | raw : plain c = true → Read (c::xs) c xs
  | fixed : RegExpIdentifier.fixed tail = some (u,xs) → Read (92::117::tail) u xs

theorem read_one (ok : read s = some (u,t)) : Read s u t := by
  unfold read at ok
  split at ok
  next => exact .fixed ok
  next =>
    split at ok
    next allowed => cases ok;exact .raw allowed
    next => cases ok
  next => cases ok

theorem lead_remains (digits : RegExpIdentifier.fixed xs = some (u,t)) :
    read (92::117::xs) = some (u,t) := digits

def parts : Nat → Text → Option (List Member × Text)
  | 0,_ => none
  | n+1,xs => match xs with
    | 93::rest => some ([],rest)
    | _ => do
      let (u,t) ← read xs
      let (ms,v) ← parts n t
      return (.atom (.literal u)::ms,v)

inductive Parts : Text → List Member → Text → Prop where
  | close : Parts (93::xs) [] xs
  | next : Read s u t → Parts t ms v → Parts s (.atom (.literal u)::ms) v

theorem parsed (ok : parts n s = some (ms,t)) : Parts s ms t := by
  induction n generalizing s ms t with
  | zero => cases ok
  | succ n ih =>
    unfold parts at ok
    split at ok
    next => cases ok;exact .close
    next =>
      obtain ⟨⟨u,a⟩,head,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨ys,b⟩,tail,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .next (read_one head) (ih tail)

end JsProof.Objects.RegExpUnitParts
