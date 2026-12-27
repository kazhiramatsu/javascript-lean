import Test262UnicodeNames
import Test262GlobalNames

/-!
IdentifierName front end over Unicode scalars. The replay checks the
original body with String.ofList before using the proposed characters.
Every accepted escape contributes one scalar to the decoded key.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Unicode.Read
open Values

abbrev Input := List Char

def hex (c : Char) : Option Nat :=
  if JsProof.digit c then some (c.toNat - 48)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

def hexDigits (acc : Nat) : Nat → Input → Option (Nat × Input)
  | 0, _ => none
  | _+1, [] => none
  | _+1, '}' :: rest => some (acc,rest)
  | fuel+1, c :: cs => do hexDigits (16 * acc + (← hex c)) fuel cs

def escape : Input → Option (Nat × Input)
  | '{' :: c :: rest => do hexDigits (← hex c) 6 rest
  | a :: b :: c :: d :: rest => do
    return (((16 * (← hex a) + (← hex b)) * 16 + (← hex c)) * 16 + (← hex d),rest)
  | _ => none

def next : Input → Option (Nat × Input)
  | [] => none
  | '\\' :: 'u' :: rest => escape rest
  | c :: cs => some (c.toNat,cs)

def admissible (n : Nat) : Bool :=
  decide (n ≤ 0x10ffff ∧ (n < 0xd800 ∨ 0xe000 ≤ n))

def more (rev : List Nat) : Nat → Input → List Nat × Input
  | 0, cs => (rev.reverse,cs)
  | fuel+1, cs =>
    match next cs with
    | some (n,rest) =>
      if admissible n && follow n then more (n::rev) fuel rest
      else (rev.reverse,cs)
    | none => (rev.reverse,cs)

/-- The ASCII branch excludes all reserved words and all globals of
    the observation realm. A non-ASCII key cannot be any of these. -/
def allowed (points : List Nat) : Bool :=
  if points.any (fun n => n ≥ 128) then true
  else
    let spelling := String.ofList (points.map Char.ofNat)
    identifier spelling && !Realm.scriptNames.contains spelling

def binding (cs : Input) : Option (Text × Input) :=
  match next cs with
  | none => none
  | some (n,rest) =>
    if admissible n && start n then
      let (points,after) := more [n] 63 rest
      if allowed points then some (units points,after) else none
    else none

private theorem extension {rev fuel cs points after} (hit : more rev fuel cs = (points,after)) :
    ∃ extra, points = rev.reverse ++ extra ∧ ∀ m ∈ extra, scalar m ∧ follow m = true := by
  induction fuel generalizing rev cs with
  | zero =>
    cases hit
    exact ⟨[],(List.append_nil _).symm,fun _ no => nomatch no⟩
  | succ fuel ih =>
    rw [more] at hit
    cases one : next cs with
    | none =>
      rw [one] at hit
      cases hit
      exact ⟨[],(List.append_nil _).symm,fun _ no => nomatch no⟩
    | some p =>
      obtain ⟨cp,tail⟩ := p
      simp only [one] at hit
      split at hit
      · next valid =>
        obtain ⟨extra,eq,checked⟩ := ih hit
        have info := Bool.and_eq_true_iff.mp valid
        rw [List.reverse_cons,List.append_assoc] at eq
        refine ⟨cp::extra,eq,?_⟩
        intro m found
        cases found with
        | head =>
          refine ⟨?_,info.2⟩
          unfold scalar
          exact of_decide_eq_true info.1
        | tail _ m => exact checked _ m
      · cases hit
        exact ⟨[],(List.append_nil _).symm,fun _ no => nomatch no⟩

theorem decoded {cs name after} (hit : binding cs = some (name,after)) :
    ∃ n rest points, next cs = some (n,rest) ∧ scalar n ∧ start n = true ∧
      more [n] 63 rest = (points,after) ∧ allowed points = true ∧ name = units points := by
  rw [binding] at hit
  cases x : next cs with
  | none => rw [x] at hit; cases hit
  | some p =>
    obtain ⟨n,rest⟩ := p
    simp only [x] at hit
    split at hit
    · next ok =>
      have h := Bool.and_eq_true_iff.mp ok
      have valid : scalar n := by
        unfold scalar
        exact of_decide_eq_true h.1
      obtain ⟨pts,tail,e⟩ : ∃ pts tail, more [n] 63 rest = (pts,tail) := ⟨_,_,rfl⟩
      simp only [e] at hit
      split at hit
      · next good => cases hit; exact ⟨n,rest,pts,rfl,valid,h.2,e,good,rfl⟩
      · cases hit
    · cases hit

theorem legal {cs name after} (hit : binding cs = some (name,after)) :
    ∃ first rest, scalar first ∧ start first = true ∧
      (∀ m ∈ rest, scalar m ∧ follow m = true) ∧
      allowed (first::rest) = true ∧ name = units (first::rest) := by
  obtain ⟨first,_,_,_,ok,initial,tail,allow,eq⟩ := decoded hit
  obtain ⟨rest,rfl,valid⟩ := extension tail
  exact ⟨first,rest,ok,initial,valid,allow,eq⟩

end JsProof.Test262.Unicode.Read
