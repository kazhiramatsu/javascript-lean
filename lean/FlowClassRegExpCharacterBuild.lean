import FlowClassRegExpCharacterSlices

/-! Check representability and run the Unicode property matcher on the
    encoded result. Every finite chunking yields the same input text. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.RegExp.Property.FlowMatch
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Code effect sequence fetch insist expectTrue Confirms isolate isolate_iff)
open Objects

def build (a : Atom) (b : Block) : Code W Text :=
  (encode a (b.single ++ expand b.ranges)).bind fun s =>
    (expectTrue (Strings.allowed s)).bind fun _ =>
    (isolate s (plus a)).bind fun result =>
    (expectTrue result.1).bind fun _ => .done s

theorem build_iff {a b s} {h t : W} :
    Runs machine (build a b) h s t ↔ Succeeds a b ∧ s = text b.points ∧ t = h := by
  rw [build,← b.sequence,Runs.bind_iff]
  constructor
  · rintro ⟨chars,u,generated,more⟩
    obtain ⟨each,eq,same⟩ := encode_iff.mp generated
    subst chars u
    obtain ⟨_,w,representable,test⟩ := Runs.bind_iff.mp more
    obtain ⟨yes,same⟩ := (Confirms.test ..).run.mp representable
    subst w
    obtain ⟨⟨bit,tail⟩,z,call,last⟩ := Runs.bind_iff.mp test
    obtain ⟨matchStep,eq⟩ := isolate_iff.mp call
    subst z
    obtain ⟨_,q,answer,done⟩ := Runs.bind_iff.mp last
    obtain ⟨hit,eq⟩ := (Confirms.test ..).run.mp answer
    subst q
    cases hit
    have whole := (matches_iff.mp matchStep).1
    cases done
    refine ⟨⟨b.sequence,Strings.allowed_iff.mp yes,whole,each,?_⟩,rfl,rfl⟩
    intro chunks same
    rw [chunked,same]
    exact whole
  rintro ⟨ok,rfl,rfl⟩
  exact ⟨_,_,encode_iff.mpr ⟨ok.each,rfl,rfl⟩,
    .bind ((Confirms.test ..).run.mpr ⟨Strings.allowed_iff.mpr ok.capacity,rfl⟩)
      (.bind (isolate_iff.mpr ⟨matches_iff.mpr ⟨ok.whole,rfl⟩,rfl⟩)
        (.bind ((Confirms.test ..).run.mpr ⟨rfl,rfl⟩) .done))⟩

end JsProof.RegExp.Property.FlowMatch
