import Test262RegExpNestRealm

/-! A constructor with omitted flags. The grammar proof decodes
the string built by the loops. Count and matcher are derived from
the pattern, independently of how the expected array will be built. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.RegExpNest
open Objects
open Values (Text)
open StringScripts (getter)
open Objects.RegExpNest (spelling captures nested rule grammar Compiled slot_count)
open RegExpConstructor (Converted raw zero)
open RegExpSweep (text)

def native := RegExpMatch.nativeOps {} 0 none

structure Constructed (s : Text) (g : Bool) (n : Nat) : Prop where
  name : RegExpModifier.ctorName.Read initial
  brand : StringFlags.isRegExp {} initial (text (spelling g s n)) = some (.normal false,initial)
  prototype : RegExpModifier.proto.Read initial
  vacant : initial.node rx = none
  allocation : ∃ h, initial.allocate (raw StringFlags.prototype) = (rx,h) ∧
    h.node rx = some (raw StringFlags.prototype) ∧
    Converted native h (text (spelling g s n)) (.normal (spelling g s n),h) ∧
    Converted native h .undef (.normal [],h) ∧
    Compiled 1 (spelling g s n) (nested s g 1 n) (1 + captures g n) ∧
    (nested s g 1 n).slots.length = (rule s g n).count ∧
    (rule s g n).count < Arrays.maxLength ∧
    Set getter h rx RegExpExec.lastKey zero (.object rx) 3 (.normal true,world)
  instanceAt : world.node rx = some StringFlags.literal

theorem constructed (ok : Valid s n) (g : Bool) : Constructed s g n := by
  let h := (initial.allocate (raw StringFlags.prototype)).2
  refine ⟨initialized.2.1,rfl,initialized.2.2.1,initial.allocate_fresh StringFlags.literal,
    ⟨h,rfl,initial.node_allocate _,?_,?_,grammar ok.letters _ _ _,slot_count ..,
      ok.slots g,RegExpConstructor.set_zero initial _ getter 2⟩,
    initial.node_allocate StringFlags.literal⟩
  · exact RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive (ok.assembled g) _ h)
  · exact RegExpConstructor.convert_iff.mp rfl

end JsProof.Test262.RegExpNest
