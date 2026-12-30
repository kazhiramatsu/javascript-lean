import Test262RegExpGuardedLookup

/-! Direct test and @@match both call the inherited exec. The test
result is false. For @@match the flags getter observes all eight
properties, selects the non-global path, and returns null. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpGuarded
open Objects
open Values (Text Datum Number)
open StringScripts (World State)
open Objects.RegExpContext (Rule Term)
open RegExpShortInput (unit leading Enough)
open RegExpTemplate (text)
open RegExpSteps (ops)
open RegExpExec (execKey lastKey)
open RegExpDisplay (Original Render)
open Objects.RegExpContext.Entry (dispatch)
open StringMatchIterator (builtinExec)
open RegExpRecompile (scope ports readsFlags)
open PrimitiveHome (key)

def library (i : ObjectId) (p : Probe) : Objects.RegExpMatches.Ops State :=
  ⟨dynamic i p,StringFlags.accessor,1,fun _ => 1⟩

def site := RegExpStrictReset.Method.matching.site
def testTarget (i : ObjectId) := RegExpCursor.Method.test.lookup i

def flagsCheck (h : World) (i : ObjectId) :=
  field h i StringScripts.matchKey (.object StringFlags.matcher) && ports (snapshot h) i

def enabled (h : World) (i : ObjectId) (p : Probe) :=
  guardAt h i p && match p.mode with
  | .testing _ => (testTarget i).check h
  | _ => flagsCheck h i

def Tested (h : World) (i : ObjectId) (p : Probe) :=
  (testTarget i).Read h ∧
    RegExpUnit.test (dynamic i p) h (.object i) (text p.subject) = some (.normal false,h)

def Matched (h : World) (i : ObjectId) (p : Probe) :=
  Get (dynamic i p).getter h i StringScripts.matchKey (.object i) 3
    (.normal (.object StringFlags.matcher),h) ∧
  Objects.RegExpMatches.Executed (library i p) h (.object i) (text p.subject)
    (.normal (.primitive .null),h)

theorem tested_null (loc : Local h i p) (ok : (testTarget i).check h = true) :
    Tested h i p := by
  refine ⟨RegExpMatch.Lookup.read ok,?_⟩
  rw [RegExpUnit.test]
  rw [show Strings.toText (dynamic i p).strings h (text p.subject) =
      some (.normal p.subject,h) from Strings.Composition.as_text loc.bound.subject _ _]
  dsimp only [Outcome.after,Bind.bind,Option.bind,Outcome.bind]
  rw [RegExpExec.run_iff.mpr loc.dynamicCall]
  rfl

theorem match_null (loc : Local h i p) (ok : flagsCheck h i = true) :
    Matched h i p := by
  obtain ⟨symbol,flags⟩ := Bool.and_eq_true_iff.mp ok
  have access := readsFlags (matchedOriginal p) flags
  have input := Strings.coerce_iff.mp (Strings.Composition.as_text loc.bound.subject
    (dynamic i p).strings h)
  have empty := Strings.coerce_iff.mp (Strings.MatchCreation.primitive
    (s:=[]) rfl (dynamic i p).strings h)
  refine ⟨data _ symbol,.normal input (.normal access (.normal empty ?_))⟩
  exact .normal loc.dynamicCall rfl

def Result (h : World) (i : ObjectId) (p : Probe) :=
  match p.mode with
  | .testing _ => Tested h i p
  | _ => Matched h i p

theorem invoked (ok : enabled h i p = true) : Local h i p ∧ Result h i p := by
  obtain ⟨valid,hit⟩ := Bool.and_eq_true_iff.mp ok
  have loc := local_ok valid
  refine ⟨loc,?_⟩
  unfold Result
  cases branch : p.mode <;> rw [branch] at hit
  · exact tested_null loc hit
  · exact match_null loc hit
  · exact match_null loc hit

end JsProof.Test262.RegExpGuarded
