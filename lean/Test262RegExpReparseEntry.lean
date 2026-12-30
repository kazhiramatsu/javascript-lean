import Test262RegExpFlagArgument

/-! Decode the first expression as a non-Unicode literal with the
legacy escape rules. Preserve its original source as well as the
matcher in the constructor's slot table. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpReparse
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open RegExpMatch (resolve Resolved Lookup resolved)
open RegExpRecompile (Machine initial runtime allocate allocated Allocated method ports
  original codes ReadsFlags readsFlags)
open Objects.RegExpRecompile (Compiled compile compiled_iff Exit)
open RegExpInstantiate (dispatch Dispatched dispatched)
open RegExpModifier (Source createRx Entered entered)
open RegExpFlagArgument (ops mode)
open RegExpContext (Literal)
open RegExpRecompile (realm)
open StringScripts (World)

def install (m : Machine) (s : Source) (p : Literal) (i : ObjectId) (h : World) :=
  m.install i ⟨s.x.pattern,s.x.code,.units p.rule⟩ h

def allocateLegacy (m : Machine) (s : Source) : Option (ObjectId × Machine) := do
  let (p,i,u) ← createRx (realm m) s
  if (m.slots i).isNone then some (i,install m s p i u.heap) else none

structure AllocatedLegacy (m : Machine) (s : Source) (i : ObjectId) (u : Machine) : Prop where
  fresh : m.slots i = none
  parsed : ∃ p r, Entered (realm m) s p i r ∧ u.heap = r.heap ∧
    u.slots i = some ⟨s.x.pattern,s.x.code,.units p.rule⟩
  retained : ∀ j, j ≠ i → u.slots j = m.slots j

theorem allocatedLegacy (ok : allocateLegacy m s = some (i,u)) :
    AllocatedLegacy m s i u := by
  obtain ⟨⟨p,j,r⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
  dsimp only at ok
  split at ok
  next enough =>
    cases ok
    refine ⟨?_,⟨p,r,entered made,rfl,Objects.RegExpRecompile.here _ _ _ _⟩,?_⟩
    · cases slot : m.slots i with
      | none => rfl
      | some => rw [slot] at enough;cases enough
    · intro k ne
      exact Objects.RegExpRecompile.other _ _ _ ne
  next => cases ok

end JsProof.Test262.RegExpReparse
