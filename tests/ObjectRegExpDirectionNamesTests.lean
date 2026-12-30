import ObjectRegExpDirectionNamesRun
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.RegExpDirectionNames.Tests
open RegExpDirections (Term)
open Values (Text)

def input : Text := [0xD83D,0xDE00,70,88]
def target : Term := .one ⟨[.range 88 88],false⟩

def project (q : Term) (u : Bool) (i : Nat) :=
  let p : Rule := ⟨.seq q target,[some [120]],u⟩
  (p.find input).map fun a => (a.start.index,a.stop.index,a.stop.slot i)

def prior := Term.look .backward true (.times 2 (some 2) true (.group 1 .dot))

theorem two_points : project prior true 1 = some (3,4,some [0xD83D,0xDE00]) := by
  kernel_rfl

theorem two_units : project prior false 1 = some (3,4,some [0xDE00]) := by
  kernel_rfl

theorem empty_group : project (.group 1 (.look .backward true .dot)) true 1 =
    some (3,4,some []) := by kernel_rfl

theorem discarded : project (.look .backward false (.group 1 target)) true 1 =
    some (3,4,none) := by kernel_rfl

theorem refused : project (.look .backward false (.group 1 .dot)) true 1 = none := by
  kernel_rfl

theorem length_guard : supported ⟨prior,[],true⟩ input = false := by kernel_rfl

theorem ordinal_guard : supported ⟨.back 2,[some [97]],false⟩ input = false := by
  kernel_rfl

#print axioms JsProof.Objects.RegExpDirectionNames.Tests.two_points
#print axioms JsProof.Objects.RegExpDirectionNames.Tests.two_units
#print axioms JsProof.Objects.RegExpDirectionNames.Tests.empty_group
#print axioms JsProof.Objects.RegExpDirectionNames.Tests.discarded
#print axioms JsProof.Objects.RegExpDirectionNames.Tests.refused
#print axioms JsProof.Objects.RegExpDirectionNames.Tests.length_guard
#print axioms JsProof.Objects.RegExpDirectionNames.Tests.ordinal_guard

end JsProof.Objects.RegExpDirectionNames.Tests
