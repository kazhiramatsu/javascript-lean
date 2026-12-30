import Test262RegExpBracedZero

/-! A successful allocation with the short pattern can be transported
to the actual padded source. Both runs initialize lastIndex and install
the same executable code, while their literal spelling remains separate. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.RegExpBraced
open Objects
open Values (Text Number Datum)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern Class Member Code AnswerId)
open RegExpRawUnits (Rule code inspect Inspected inspected)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)
open Objects.Compound.Power (Engine ExactAt)

def rx (box : Bool) (n : Nat) : Literal := ⟨pattern box n,[117]⟩
def site (box : Bool) (n : Nat) : Text := 47 :: (pattern box n ++ [47,117])

theorem padded_compiles (box : Bool) (n : Nat) :
    compile (pattern box n) [117] = some (.points (code (one 0x1234))) := by
  let p := pattern box n
  have hit : RegExpCodePoint.expression false .empty 64 p = some (one 0x1234) := by
    have shape := term box n
    change RegExpCodePoint.term false p = _ at shape
    cases eq : p with
    | nil =>
      rw [eq] at shape
      cases shape
    | cons c cs =>
      rw [eq] at shape
      rw [RegExpCodePoint.expression,shape]
      rfl
  change (do return Rule.points (code (← RegExpCodePoint.expression false .empty 64 p))) = _
  rw [hit]
  rfl

theorem zero_all {f : Nat → Bool} (n : Nat) (good : f 48 = true) :
    (List.replicate n 48).all f = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.all_cons,good,ih];rfl

theorem safe (box : Bool) (n : Nat) : (pattern box n).all RegExpRawUnits.safe = true := by
  have h := zero_all (f := RegExpRawUnits.safe) n rfl
  cases box <;> simp only [pattern,Bool.false_eq_true,ite_false,ite_true,packet,
    List.all_cons,List.all_append,h] <;> rfl

theorem extent (box : Bool) (n : Nat) :
    (pattern box n).length = n + (if box then 11 else 9) := by
  cases box <;> simp only [pattern,Bool.false_eq_true,ite_false,ite_true,packet,
    List.length_cons,List.length_append,List.length_replicate] <;> rfl

theorem small (box : Bool) (n : Nat) (bound : n + 14 ≤ 9007199254740991) :
    Strings.allowed (pattern box n) = true ∧ Strings.allowed (site box n) = true := by
  have h := zero_all (f := fun u => decide (u < 65536)) n rfl
  have base : (pattern box n).all (fun u => decide (u < 65536)) = true := by
    cases box <;> simp only [pattern,Bool.false_eq_true,ite_false,ite_true,packet,
      List.all_cons,List.all_append,h] <;> rfl
  unfold Strings.allowed
  constructor
  · refine Bool.and_eq_true_iff.mpr ⟨base,decide_eq_true ?_⟩
    rw [extent]
    exact Nat.le_trans (Nat.add_le_add_left (by cases box <;> decide) _) bound
  · refine Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true ?_⟩
    · rw [site,List.all_cons,List.all_append,base];rfl
    · rw [site,List.length_cons,List.length_append,extent]
      cases box
      · exact Nat.le_trans (Nat.add_le_add_left (show 12 ≤ 14 by decide) n) bound
      · exact bound

theorem typed_site (box : Bool) (n : Nat) :
    RegExpRawUnits.Delimited (site box n) (rx box n) :=
  ⟨rfl,safe box n,by cases box <;> rfl,rfl⟩

theorem created (r : Realm) (box : Bool) (bound : n + 14 ≤ 9007199254740991) :
    createRx language r (rx box n) = createRx language r (rx box 0) := by
  have same : RegExpModifier.canEnter r.heap (rx box n).source =
      RegExpModifier.canEnter r.heap (rx box 0).source := by
    unfold RegExpModifier.canEnter
    dsimp only [Literal.source,rx]
    rw [(small box n bound).1,(small box 0 (by decide)).1]
    rfl
  unfold createRx
  rw [same]
  dsimp only [rx,language]
  rw [padded_compiles,padded_compiles]

end JsProof.Test262.RegExpBraced
