import Test262PropertyEscapes
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

namespace JsProof.Test262.PropertyEscapes.Controls
open RegExp.Property

def positive : Block := ⟨[1,5],[(100,127)]⟩
def negative : Block := ⟨[128],[(130,160)]⟩
def astral : Block := ⟨[0x10FFFF],[(0x10000,0x10800)]⟩
def all : Block := ⟨[],[(0xdc00,0xdfff),(0,0xdbff),(0xe000,0x10ffff)]⟩

theorem inside : (Program.mk 0 positive (some negative)).check = true := by kernel_rfl
theorem beforeBound : (Program.mk 0 positive (some ⟨[127],[]⟩)).check = false := by kernel_rfl
theorem stringJoin :
    "\n    0x000001" ++ ",\n    0x000005" = Spelling.part Spelling.point true ([1] ++ [5]) :=
  Spelling.join (xs := [1]) (ys := [5]) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
theorem collision : (Spelling.call true "ASCII" == Spelling.call false "ASCII") = false :=
  by kernel_rfl
theorem emptyAny : (Program.mk 3 all none).check = true := by kernel_rfl
theorem emptyOther : (Program.mk 0 positive none).check = false := by kernel_rfl
theorem many : (Program.mk 0 positive (some astral)).check = true := by kernel_rfl
theorem crossPair :
    (Block.mk [0xd800] [(0xdc00,0xdfff)]).ok (atom 3 false) = false := by kernel_rfl
theorem invalidPoint :
    (Block.mk [0x110000] []).ok (atom 0 true) = false := by kernel_rfl
theorem impossible :
    (Block.mk [] [(0,0x10ffff)]).ok (atom 3 false) = false := by kernel_rfl
theorem overlong :
    (Block.mk [] [(0xe000,0x10ffff),(0xe000,0x10ffff)]).ok (atom 3 false) = false := by kernel_rfl
theorem emptyInput : (Block.mk [] []).ok (atom 3 false) = false := by kernel_rfl
theorem badPair : (Block.mk [] [(16,15)]).ok (atom 0 false) = false := by kernel_rfl
theorem emptyRepeat : ¬ Matches (atom 0 true) [] := noEmpty
theorem upperBound : (Program.mk 0 ⟨[],[(1,128)]⟩ (some negative)).check = false := by kernel_rfl
theorem noJoin : (Spelling.part Spelling.point false [65] == "\n    0x000041") = false :=
  by kernel_rfl

end JsProof.Test262.PropertyEscapes.Controls

#print axioms JsProof.RegExp.Property.Atom
#print axioms JsProof.RegExp.Property.Atom.accepts
#print axioms JsProof.RegExp.Property.Consume
#print axioms JsProof.RegExp.Property.Repeat
#print axioms JsProof.RegExp.Property.Matches
#print axioms JsProof.RegExp.Property.text
#print axioms JsProof.RegExp.Property.Packed
#print axioms JsProof.RegExp.Property.text_append
#print axioms JsProof.RegExp.Property.text_size
#print axioms JsProof.RegExp.Property.Packed.valid
#print axioms JsProof.RegExp.Property.Packed.capacity
#print axioms JsProof.RegExp.Property.Packed.next
#print axioms JsProof.RegExp.Property.Packed.point
#print axioms JsProof.RegExp.Property.Packed.repeat
#print axioms JsProof.RegExp.Property.Packed.matches
#print axioms JsProof.RegExp.Property.Consume.advances
#print axioms JsProof.RegExp.Property.noEmpty
#print axioms JsProof.RegExp.Property.expand
#print axioms JsProof.RegExp.Property.size
#print axioms JsProof.RegExp.Property.fits
#print axioms JsProof.RegExp.Property.expanded_size
#print axioms JsProof.RegExp.Property.fits_sound
#print axioms JsProof.RegExp.Property.Block
#print axioms JsProof.RegExp.Property.Block.spans
#print axioms JsProof.RegExp.Property.Block.points
#print axioms JsProof.RegExp.Property.Block.sequence
#print axioms JsProof.RegExp.Property.pieces
#print axioms JsProof.RegExp.Property.chunked
#print axioms JsProof.RegExp.Property.Block.ok
#print axioms JsProof.RegExp.Property.Succeeds
#print axioms JsProof.RegExp.Property.Packed.each
#print axioms JsProof.RegExp.Property.passes
#print axioms JsProof.RegExp.Property.Entry
#print axioms JsProof.RegExp.Property.Index
#print axioms JsProof.RegExp.Property.Index.lookup
#print axioms JsProof.RegExp.Property.Denotes
#print axioms JsProof.RegExp.Property.lookup_denotes
#print axioms JsProof.RegExp.Property.outside
#print axioms JsProof.RegExp.Property.outside_sound
#print axioms JsProof.RegExp.Property.Atom.covers
#print axioms JsProof.RegExp.Property.Atom.covered
#print axioms JsProof.RegExp.Property.consecutive
#print axioms JsProof.RegExp.Property.consecutive_length
#print axioms JsProof.RegExp.Property.separate
#print axioms JsProof.RegExp.Property.consecutive_packed
#print axioms JsProof.RegExp.Property.UCD.count
#print axioms JsProof.RegExp.Property.UCD.catalogue
#print axioms JsProof.RegExp.Property.Spelling.hex
#print axioms JsProof.RegExp.Property.Spelling.point
#print axioms JsProof.RegExp.Property.Spelling.interval
#print axioms JsProof.RegExp.Property.Spelling.line
#print axioms JsProof.RegExp.Property.Spelling.lines
#print axioms JsProof.RegExp.Property.Spelling.part
#print axioms JsProof.RegExp.Property.Spelling.lines_append
#print axioms JsProof.RegExp.Property.Spelling.join
#print axioms JsProof.RegExp.Property.Spelling.name
#print axioms JsProof.RegExp.Property.Spelling.introText
#print axioms JsProof.RegExp.Property.Spelling.close
#print axioms JsProof.RegExp.Property.Spelling.between
#print axioms JsProof.RegExp.Property.Spelling.call
#print axioms JsProof.RegExp.Property.Spelling.calls
#print axioms JsProof.RegExp.Property.Spelling.finish
#print axioms JsProof.RegExp.Property.Spelling.assemble
#print axioms JsProof.RegExp.Property.Spelling.build
#print axioms JsProof.RegExp.Property.Spelling.built
#print axioms JsProof.RegExp.Property.Spelling.emptyTest
#print axioms JsProof.RegExp.Property.Spelling.endText
#print axioms JsProof.Test262.PropertyEscapes.entry
#print axioms JsProof.Test262.PropertyEscapes.atom
#print axioms JsProof.Test262.PropertyEscapes.Calls
#print axioms JsProof.Test262.PropertyEscapes.allCalls
#print axioms JsProof.Test262.PropertyEscapes.Checked
#print axioms JsProof.Test262.PropertyEscapes.checked
#print axioms JsProof.Test262.PropertyEscapes.Last
#print axioms JsProof.Test262.PropertyEscapes.validLast
#print axioms JsProof.Test262.PropertyEscapes.valid_last
#print axioms JsProof.Test262.PropertyEscapes.Program
#print axioms JsProof.Test262.PropertyEscapes.Program.source
#print axioms JsProof.Test262.PropertyEscapes.Program.check
#print axioms JsProof.Test262.PropertyEscapes.Executes
#print axioms JsProof.Test262.PropertyEscapes.Pass
#print axioms JsProof.Test262.PropertyEscapes.pass
#print axioms JsProof.Test262.PropertyEscapes.Controls.inside
#print axioms JsProof.Test262.PropertyEscapes.Controls.beforeBound
#print axioms JsProof.Test262.PropertyEscapes.Controls.stringJoin
#print axioms JsProof.Test262.PropertyEscapes.Controls.collision
#print axioms JsProof.Test262.PropertyEscapes.Controls.emptyAny
#print axioms JsProof.Test262.PropertyEscapes.Controls.emptyOther
#print axioms JsProof.Test262.PropertyEscapes.Controls.many
#print axioms JsProof.Test262.PropertyEscapes.Controls.crossPair
#print axioms JsProof.Test262.PropertyEscapes.Controls.invalidPoint
#print axioms JsProof.Test262.PropertyEscapes.Controls.impossible
#print axioms JsProof.Test262.PropertyEscapes.Controls.overlong
#print axioms JsProof.Test262.PropertyEscapes.Controls.emptyInput
#print axioms JsProof.Test262.PropertyEscapes.Controls.badPair
#print axioms JsProof.Test262.PropertyEscapes.Controls.emptyRepeat
#print axioms JsProof.Test262.PropertyEscapes.Controls.upperBound
#print axioms JsProof.Test262.PropertyEscapes.Controls.noJoin
