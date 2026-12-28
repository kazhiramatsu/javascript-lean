import Test262RegExpSplitSpeciesSite
import Test262RegExpMatchTrigger
import ObjectSpeciesFallback

/-! Sticky matching on a default species and an explicit throwing
constructor. An ordinary receiver has no internal source. Its ToString
has to produce the same character class that was compiled. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitSpecies
open Objects
open RegExpMatch (Construct custom Custom custom_iff operations)
open RegExpParts (Literal)
open StringScripts (World State)
open StringMatchIterator (ctor)

def Site.scope (s : Site) : StringFlags.Scope :=
  match s.pat with
  | none => {}
  | some p => {slots := [(s.id,p.parsed.flags)]}

def Site.code (s : Site) : Option Literal :=
  match s.pat with
  | none => RegExpParts.literal "/[object Object]/"
  | some p => some p

def Site.native (s : Site) (p : Literal) (i : ObjectId) :=
  {RegExpParts.intrinsic s.scope i p with
    original := fun x => if i = x then s.pat.map Literal.pattern else none}

def Site.construct (s : Site) (m : Mark) : Construct := fun h c i f => do
  if c = ctor then
    let p ← s.code
    RegExpConstructor.run (s.native p i) h i f
  else if m = some c then custom c () RegExpMatchError.build h i f
  else none

theorem native_iff {s : Site} :
    s.construct m h ctor i f = some out ↔
      ∃ p, s.code = some p ∧ RegExpConstructor.Built (s.native p i) h i f out := by
  rw [Site.construct,ite_eq_left rfl]
  constructor
  · intro hit
    obtain ⟨p,found,ok⟩ := Assign.bind_some_iff.mp hit
    exact ⟨p,found,RegExpConstructor.run_iff.mp ok⟩
  · rintro ⟨p,found,ok⟩
    rw [found]
    exact RegExpConstructor.run_iff.mpr ok

theorem throwing_iff {s : Site} (other : fn ≠ ctor) :
    s.construct (some fn) h fn i f = some out ↔
      Custom fn () RegExpMatchError.build h i f out := by
  rw [Site.construct,ite_eq_right other,ite_eq_left rfl]
  exact custom_iff

def Site.ops (s : Site) (m : Mark) : RegExpSplit.Ops State :=
  let lib := operations s.scope m (s.construct m)
  let base := {lib with species.constructible := fun h i =>
    if i = now then Constructors.isConstructor (.method nowMethod)
    else lib.species.constructible h i}
  ⟨base,RegExpParts.execute [] s.code,1,RegExpParts.budget,512⟩

theorem clock_absent (s : Site) (m : Mark) (h : World) :
    (s.ops m).realm.species.constructible h now = false := by
  dsimp only [Site.ops]
  rw [ite_eq_left rfl];rfl

theorem clock_rejected (s : Site) (m : Mark)
    (first : Get (s.ops m).realm.species.getter h i SpeciesConstructor.ctorKey
      (.object i) 3 (.normal (.object j),t))
    (second : Get (s.ops m).realm.species.getter t j StringMatchIterator.species
      (.object j) 3 (.normal (.object now),u)) :
    SpeciesConstructor.Selected (s.ops m).realm.species h i (.typeError,u) :=
  SpeciesConstructor.species_rejected first second (clock_absent s m u)

end JsProof.Test262.RegExpSplitSpecies
