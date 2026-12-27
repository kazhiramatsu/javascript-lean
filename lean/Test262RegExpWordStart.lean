import Test262RegExpWordTrace

/-! The internal closure captures the clone, original subject and flags.
The bare iterator object is allocated only after the clone and its
lastIndex transfer. A match is never attempted during creation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWord
open Objects
open Values (Text)
open StringScripts (World proto)
open RegExpIterator (prototype matcher clone Cloned)

def launch (g : Bool) := (matcher g).2.heap.allocate (proto prototype)

structure Started (g : Bool) (s : Text) : Prop where
  captured : Cloned .word s g (clone .word s g)
  pattern : (clone .word s g).pattern.source = [92,119]
  receiver : (clone .word s g).id = matcherId
  generator : (launch g).1 = generatorId
  fresh : (matcher g).2.heap.node generatorId = none
  ready : Live intrinsic (.ready 0) (launch g).2

theorem started (g : Bool) (ok : Text.Representable s) : Started g s :=
  ⟨RegExpIterator.cloned _ ok _,rfl,rfl,rfl,(matcher g).2.heap.allocate_fresh (proto prototype),
    ⟨rfl,rfl,rfl,rfl,.native⟩⟩

theorem repeated_iff {s : Text} (ok : Text.Representable s) (g : Bool) :
    Strings.WordPattern.validate g s (.ready 0) xs = true ↔
      ∃ h u, Compared intrinsic g s (.ready 0) (launch g).2 xs h ∧
        Applied intrinsic g s .completed h Strings.WordPattern.done u := by
  have live := (started g ok).ready
  have beginState := Strings.WordPattern.initial g s
  constructor
  · intro passes
    obtain ⟨h,ran,after⟩ := compare live ok.2 beginState
      ((Strings.WordPattern.validate_iff ok.2 beginState).mp passes)
    obtain ⟨u,again⟩ := repeated after ok.2 g
    exact ⟨h,u,ran,again⟩
  · rintro ⟨h,_,ran,_⟩
    exact (compare_iff live ok.2 beginState).mpr ⟨h,ran⟩

end JsProof.Test262.RegExpWord
