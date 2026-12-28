import Test262RegExpInvalidControlExec

/-! RegExp construction for a primitive BMP string or a checked
regexp literal. Annex B.1.2 uses the same allocation, conversion,
and Set(lastIndex,+0) as the ordinary grammar. In particular, the
pattern passed to new RegExp may contain a raw LineTerminator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpInvalidControl
open Objects
open Values (Text)
open StringScripts (World)
open StringFlags (Realm)
open RegExpGlyph (Frame)
open RegExpContext (Literal Invoked)
open Objects.RegExpContext (Rule)
open StringFlags (create original)
open RegExpModifier (ctorName proto)
open RegExpConstructor (Converted raw zero)
open RegExpGlyph (request)

def compile (s : Text) : Option Literal :=
  let cs := s.map Char.ofNat
  if Strings.allowed s && decide (cs.map Char.toNat = s) then RegExpLegacy.compile cs
  else none

structure Parsed (s : Text) (p : Literal) : Prop where
  codeUnits : (s.map Char.ofNat).map Char.toNat = s
  parsed : RegExpLegacy.compile (s.map Char.ofNat) = some p
  expression : ∃ first,
    RegExpLegacy.parseBody 0 (s.map Char.ofNat) = some (first,p.rule.count,[]) ∧
    RegExpLegacy.parseBody p.rule.count (s.map Char.ofNat) = some (p.rule.body,p.rule.count,[])
  numbered : p.rule.body.upper ≤ p.rule.count ∧ p.rule.count = p.rule.body.slots.length
  noFlags : p.flags = []

theorem parsed_pattern (ok : compile s = some p) :
    Strings.allowed s = true ∧ Parsed s p := by
  unfold compile at ok
  dsimp only at ok
  split at ok
  next good =>
    obtain ⟨small,exact⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨first,counted,body,upper,slots,empty⟩ := RegExpLegacy.complete ok
    exact ⟨small,of_decide_eq_true exact,ok,⟨first,counted,body⟩,⟨upper,slots⟩,empty⟩
  next => cases ok

structure Constructed (literal : Bool) (s : Text) (p : Literal) (r : Realm)
    (i : ObjectId) (u : Realm) : Prop where
  lookup : literal = false → ctorName.Read r.heap ∧
    StringFlags.isRegExp r.scope r.heap (.primitive (.text s)) = some (.normal false,r.heap)
  prototype : proto.Read r.heap
  fresh : r.heap.node i = none
  initialized : ∃ h,
    r.heap.allocate (raw StringFlags.prototype) = (i,h) ∧
    h.node i = some (raw StringFlags.prototype) ∧
    Converted (RegExpMatch.nativeOps r.scope 0 none) h (.primitive (.text s)) (.normal s,h) ∧
    Converted (RegExpMatch.nativeOps r.scope 0 none) h .undef (.normal [],h) ∧
    Parsed s p ∧
    Objects.Set StringScripts.getter h i RegExpExec.lastKey zero (.object i) 3 (.normal true,u.heap)
  receiver : u.heap.node i = some StringFlags.literal
  flags : original u.scope i = some []
  frame : Frame u.heap
  append : ∀ j o, r.heap.node j = some o → u.heap.node j = some o

theorem constructed {r : Realm} (old : Frame r.heap) (ok : compile s = some p)
    (literal : Bool) : Constructed literal s p r (create r []).1 (create r []).2 := by
  obtain ⟨size,parsed⟩ := parsed_pattern ok
  have alloc := StringFlags.fresh r []
  let t := (r.heap.allocate (raw StringFlags.prototype)).2
  exact ⟨fun _ => ⟨RegExpGlyph.name old,rfl⟩,RegExpGlyph.prototype old,alloc.1,
    ⟨t,rfl,r.heap.node_allocate _,
      RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive size _ t),
      RegExpConstructor.convert_iff.mp rfl,parsed,
      RegExpConstructor.set_zero r.heap _ StringScripts.getter 2⟩,
    alloc.2.1,alloc.2.2.1,old.grow _,fun _ _ h => Heap.allocate_preserves h _⟩

end JsProof.Test262.RegExpInvalidControl
