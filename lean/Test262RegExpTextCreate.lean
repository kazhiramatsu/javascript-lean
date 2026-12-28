import Test262RegExpTextStart
import Test262RegExpCodePoint

/-! This fragment retains no references to earlier RegExp objects.
Each new inline literal supplies its own flags and code. Only the
full-Unicode branch without case folding is eligible. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpText
open Objects
open RegExpSetSite (Literal Entered)
open RegExpCursor (Context)
open RegExpCodePoint (language)
open StringScripts (World)

def create (h : World) (x : Literal) : Option (Context × World) := do
  let (.full p,i,u) ← RegExpSetSite.createRx language ⟨h,{}⟩ x | none
  return (⟨i,p⟩,u.heap)

def Created (h : World) (x : Literal) (c : Context) (t : World) :=
  ∃ scope, Entered language ⟨h,{}⟩ x (.full c.code) c.id ⟨t,scope⟩

theorem created (ok : create h x = some (c,t)) : Created h x c t := by
  obtain ⟨⟨p,i,u⟩,made,done⟩ := Assign.bind_some_iff.mp ok
  cases p with
  | folding => cases done
  | full =>
    cases done
    exact ⟨u.scope,RegExpSetSite.entered made⟩

theorem compiled (ok : Created h x c t) :
    RegExpCodePoint.compile x.pattern x.flags = some (.full c.code) := by
  obtain ⟨_,valid⟩ := ok
  obtain ⟨_,_,_,_,_,hit,_⟩ := valid.initialized
  exact hit

end JsProof.Test262.RegExpText
