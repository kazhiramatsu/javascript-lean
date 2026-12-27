import Test262ClassPrivateSharedObserve

/-!
A source constructor is run twice on distinct fresh receivers.
The initial field effects and all constructor assertions complete
before the next instance is allocated. Public getters on both receivers
must expose the very same function object as their private slots.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateShared
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (observe Observed observe_iff)
open FunctionMetadata (ascii)
open CompoundPrivate (applyCode)

def create (s : Script) (site : Site) (h : World) : Option (ObjectId × World) := do
  let (i,t) ← construct h
  guard (inspect s site t i)
  let u ← measure true site t i s.body s.inside
  return (i,u)

def Created (s : Script) (site : Site) (h : World) (i : ObjectId) (t : World) :=
  ∃ made, Classes.construct applyCode h "C" = some (.normal i,made) ∧
    Inspected s site made i ∧ Measured true site made i s.body s.inside t

def compareBoth (s : Script) (site : Site) (h : World) (i j : ObjectId) :=
  decide (i ≠ j) &&
    decide (Classes.bound h "C" = some site.owner) &&
    decide (observe h site.owner (key "prototype") .read = some (.object site.proto)) &&
    hasProp h site.proto s.ownProto && hasProp h site.owner s.ownClass && hasProp h i s.ownFirst &&
    decide (direct h (site.addr i) = some (.object site.fn)) &&
    decide (direct h (site.addr j) = some (.object site.fn)) &&
    decide (via h i (key "ref") = some (.object site.fn)) &&
    decide (via h j (key "ref") = some (.object site.fn))

def Compared (s : Script) (site : Site) (h : World) (i j : ObjectId) :=
  i ≠ j ∧ Classes.bound h "C" = some site.owner ∧
    Observed h site.owner (key "prototype") .read (.object site.proto) ∧
    Visibility h site.proto s.ownProto ∧ Visibility h site.owner s.ownClass ∧
    Visibility h i s.ownFirst ∧
    Direct h (site.addr i) (.object site.fn) ∧ Direct h (site.addr j) (.object site.fn) ∧
    Via h i (key "ref") (.object site.fn) ∧ Via h j (key "ref") (.object site.fn)

def Script.run (s : Script) : Option World := do
  let (site,h) ← s.design.build
  let (c,t) ← create s site h
  let (other,u) ← create s site t
  guard (compareBoth s site u c other)
  measure false site u c s.body s.outside

def Repeated (s : Script) (z : World) :=
  ∃ site h i t j u, Built s.design site h ∧
    Created s site h i t ∧ Created s site t j u ∧ Compared s site u i j ∧
    Measured false site u i s.body s.outside z

variable {site : Site} {s : Script} {h t : World} {i j : ObjectId}

theorem create_iff : create s site h = some (i,t) ↔ Created s site h i t := by
  constructor
  · intro ok
    obtain ⟨⟨_,made⟩,allocated,ok⟩ := unpack ok
    obtain ⟨_,inside,ok⟩ := unpack ok
    obtain ⟨_,observation,done⟩ := unpack ok
    cases done
    exact ⟨made,construct_iff.mp allocated,inspect_iff.mp (guarded inside),
      measure_iff.mp observation⟩
  · rintro ⟨_,allocated,inside,observation⟩
    unfold create
    exact repack (construct_iff.mpr allocated)
      (repack (by rw [inspect_iff.mpr inside];rfl) (repack (measure_iff.mpr observation) rfl))

theorem compared_iff : compareBoth s site h i j = true ↔ Compared s site h i j := by
  simp only [compareBoth,Bool.and_eq_true,visibility_iff,decide_eq_true_eq,direct_iff,via_iff,
    observe_iff,Compared,and_assoc]

theorem repeated_iff : s.run = some t ↔ Repeated s t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,installed,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,first,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,second,ok⟩ := unpack ok
    obtain ⟨_,comparison,done⟩ := unpack ok
    exact ⟨_,_,_,_,_,_,build_iff.mp installed,create_iff.mp first,create_iff.mp second,
      compared_iff.mp (guarded comparison),measure_iff.mp done⟩
  · rintro ⟨_,_,_,_,_,_,installed,first,second,comparison,done⟩
    unfold Script.run
    exact repack (build_iff.mpr installed) (repack (create_iff.mpr first)
      (repack (create_iff.mpr second)
        (repack (by rw [compared_iff.mpr comparison];rfl) (measure_iff.mpr done))))

theorem Measured.kept {inside : Bool} {d : Datum} {obs : Observation}
    (ok : Measured inside site h i d obs t) (a : Address) :
    Classes.findSlot t a = Classes.findSlot h a := by
  cases obs with
  | ordinary =>
    have eq := ok.2.1.2.2
    cases eq
    rfl
  | generator =>
    have eq := ok.2.1.2.2.2
    rw [eq]
    exact (transition_order site h i d).2.2.2.2.2 a
  | fields => rw [ok.2.2]

theorem Repeated.shared (ok : Repeated s t) :
    ∃ (site : Site) (i j : ObjectId) (u : World), i ≠ j ∧
      Classes.findSlot t (site.addr i) = some (.method site.fn) ∧
      Classes.findSlot t (site.addr j) = some (.method site.fn) ∧
      ∀ call, Get (dispatch call) u i (key "ref") (.object i) u.nodes.length
        (.normal (.object site.fn),u) ∧
      Get (dispatch call) u j (key "ref") (.object j) u.nodes.length (.normal (.object site.fn),u) := by
  obtain ⟨site,_,i,_,j,u,_,_,_,compared,observed⟩ := ok
  obtain ⟨different,_,_,_,_,_,a,b,first,second⟩ := compared
  exact ⟨site,i,j,u,different,(observed.kept _).trans a.method,(observed.kept _).trans b.method,
    fun call => ⟨first.get call,second.get call⟩⟩
end JsProof.Test262.ClassPrivateShared
