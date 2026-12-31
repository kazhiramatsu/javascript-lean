import Test262DateDefaultRowsTable

/-! ToPropertyKey runs the string-hint conversion in the same heap as the lookup. In a literal right-hand side of in, the object is allocated after evaluating the left operand but before conversion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

theorem k8 : ObjectBox.text (num 8) = some (ascii "8") := by decide +kernel
theorem k9 : ObjectBox.text (num 9) = some (ascii "9") := by decide +kernel

def find (b : Table) : Change → Option Nat
  | .none | .value _ => some b.stampValue
  | .string (.natural n) =>
    match b with
    | .numbered a y _ => if n = 8 then some a else if n = 9 then some y else none
    | .empty _ => none
  | _ => none

def Uses (h : Frame) (o : Origin) (c : Change) (m : H) (s : Text) :=
  Converts (ops h o c) 0 m (some .string) self (.normal (.primitive (c.output h.toHost)),m) ∧
  ObjectBox.text (.primitive (c.output h.toHost)) = some s

def Indexed (h : Host) (o : Origin) (b : Table) (c : Change) (n : Nat) :=
  let f := joined h b
  ∃ s, Uses f o c (area f o c) s ∧ Located (area f o c) (.string s) n

theorem indexed {b c n} (hit : find b c = some n)
    (h : Host) (o : Origin) : Indexed h o b c n := by
  cases c with
  | none =>
    cases hit
    exact ⟨_,⟨key_conversion _ _ _,rfl⟩,preserved (stamped h b) _ _⟩
  | value d =>
    cases hit
    exact ⟨_,⟨key_conversion _ _ _,rfl⟩,preserved (stamped h b) _ _⟩
  | string r =>
    cases r with
    | text => cases hit
    | natural v =>
      cases b with
      | empty => cases hit
      | numbered a y k =>
        change (if v = 8 then some a else if v = 9 then some y else none) = some n at hit
        split at hit
        · next at8 =>
          cases at8
          cases hit
          exact ⟨ascii "8",⟨key_conversion _ _ _,k8⟩,preserved (eight h _ _ _) _ _⟩
        · split at hit
          · next at9 =>
            cases at9
            cases hit
            exact ⟨ascii "9",⟨key_conversion _ _ _,k9⟩,preserved (nine h _ _ _) _ _⟩
          · cases hit

def bare (h : Host) : Frame := ⟨h,blank⟩

def rightHand (s : Text) (n : Nat) := blank.put (.string s) (.fresh (num n))

def HasInline (h : Host) (o : Origin) (c : Change) (s : Text) (n : Nat) :=
  let m := area (bare h) o c
  let t := m.allocate (rightHand s n)
  m.node t.1 = none ∧ Uses (bare h) o c t.2 s ∧
    Search t.2 t.1 (.string s) 1 (some ⟨t.1,.fresh (num n)⟩)

theorem inlineHit (h : Host) (o : Origin) (s : Text) (n : Nat) :
    HasInline h o (.string (.text s)) s n := by
  let m := area (bare h) o (.string (.text s))
  refine ⟨m.allocate_fresh _,⟨Conversion.Exotic.run_iff.mp ?_,rfl⟩,
    Search.own (m.node_allocate _) (Object.own_put _ _ _)⟩
  cases o <;> rfl

end JsProof.Test262.DateDefaultRows
