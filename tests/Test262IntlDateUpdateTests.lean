import Test262IntlDateUpdate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 650000
namespace JsProof.Test262.IntlDateUpdate.Checks
open Objects Values


open Intl.DateUpdate

open Dates (limit Epoch)

-- One tick on each side of a month boundary. The replacement is January 2.
def across : Sample := ⟨2678399999,2678400000,⟨1970,0,31,23,59,59,999⟩,1⟩
theorem across_ok : Readings across :=
  ⟨by rw [Epoch.Valid]; decide,by rw [Epoch.Valid]; decide,rfl,rfl,rfl,by decide,by decide,rfl,rfl,rfl⟩
example : across.after = 172799999 := by rfl
example : across.after < across.y := by decide
example (parts) : Runs (finish parts across) across (order parts) :=
  (verified (p:=⟨parts,order parts⟩)
    (decide_eq_true (show order parts = order parts from rfl))).valid _ across_ok (by rw [Epoch.Valid]; decide)

-- Same sample, first endpoint strictly later after setDate.
def startOfYear : Sample := ⟨0,0,⟨1970,0,1,0,0,0,0⟩,1⟩
example : Readings startOfYear :=
  ⟨by rw [Epoch.Valid]; decide,by rw [Epoch.Valid]; decide,rfl,rfl,rfl,by decide,by decide,rfl,rfl,rfl⟩
example : startOfYear.after > startOfYear.y := by decide

-- Two last representable Dates. Their getter and edit are permitted.
-- It is the first formatting call that now raises RangeError.
def last : Sample := ⟨limit,limit,⟨275760,8,13,0,0,0,0⟩,13⟩
theorem last_ok : Readings last :=
  ⟨by rw [Epoch.Valid]; decide,by rw [Epoch.Valid]; decide,rfl,rfl,rfl,by decide,by decide,rfl,rfl,rfl⟩
theorem failed_at_limit (parts) : Initial parts last ∧ Failed parts last :=
  ⟨initial last_ok parts,failed (by rw [Epoch.Valid]; decide) parts⟩

def check (s : String) :=
  match lexAll s with
  | .ok ts => (assertion ts).any fun (row : Assertion × Tokens) =>
      List.isEmpty row.2 && decide (row.1 = correct true .y .x)
  | _ => false

example : check "assert.sameValue('object',typeof dtf.formatRangeToParts(y,x));" = true := by rfl
example : check "assert.sameValue('object',typeof dtf.formatRangeToParts(x,y));" = false := by rfl
example : check "assert.sameValue('string',typeof dtf.formatRangeToParts(y,x));" = false := by rfl
example : verify ⟨true,(order true).reverse⟩ = false := by rfl

#print axioms JsProof.Test262.IntlDateUpdate.passBoth
#print axioms JsProof.Test262.IntlDateUpdate.Checks.failed_at_limit
#print axioms JsProof.Test262.IntlDateUpdate.complete
#print axioms JsProof.Objects.Intl.DateUpdate.Executed.unique
end JsProof.Test262.IntlDateUpdate.Checks
