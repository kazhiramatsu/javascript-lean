import Test262IteratorRegrowStage
import Test262Reflexivity

/-!
Independent edge, syntax and command checks for staged replay.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorRegrow.Staged
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2000000

#print axioms JsProof.Test262.IteratorFragments.Spells.nonempty
#print axioms JsProof.Test262.IteratorFragments.Spells.checked
#print axioms JsProof.Test262.IteratorFragments.single
#print axioms JsProof.Test262.IteratorFragments.pair
#print axioms JsProof.Test262.IteratorRegrow.Staged.read
#print axioms JsProof.Test262.IteratorRegrow.Staged.assemble
#print axioms JsProof.Test262.IteratorRegrow.Staged.stop
#print axioms JsProof.Test262.IteratorRegrow.Staged.more
#print axioms JsProof.Test262.IteratorRegrow.Staged.evaluated
#print axioms JsProof.Test262.IteratorRegrow.Staged.passBoth

theorem split :
    IteratorFragments.Spells (read .key) true [.action (.resize 0),.finish]
      "rab.resize(0);// done\n}\n" :=
  .pair (.atom true "rab.resize(0);// done" _ (by kernel_rfl))
    (.atom false "}\n" _ (by kernel_rfl))

theorem commentedEnd : read .key "rab.resize(0)//;\n" = none := by kernel_rfl
theorem noRemainder : read .key "rab.resize(0);oops();" = none := by kernel_rfl
theorem keepLF : read .entry
    "function ArrayEntriesHelper(ta){return\nArray.prototype.entries.call(ta);}" =
    none := by kernel_rfl
theorem badFamily : read .key "Array.prototype.values.call(lengthTracking);" =
    none := by kernel_rfl
theorem endOnly : read .entry "} // trailing\n" = some .finish := by kernel_rfl
theorem wrongOrder : assemble .entry [.consumeEntries,.forward] = none := by kernel_rfl
theorem missingEnd : commands 64 [.action (.fill 2)] = none := by kernel_rfl
theorem duplicatedEnd : commands 64 [.finish,.finish] = none := by kernel_rfl
theorem zeroed : (((IteratorResize.written 4).after 1).after 3).cell 2 = 0 := by kernel_rfl
end JsProof.Test262.IteratorRegrow.Staged

#print axioms JsProof.Test262.IteratorRegrow.Staged.split
#print axioms JsProof.Test262.IteratorRegrow.Staged.commentedEnd
#print axioms JsProof.Test262.IteratorRegrow.Staged.noRemainder
#print axioms JsProof.Test262.IteratorRegrow.Staged.keepLF
#print axioms JsProof.Test262.IteratorRegrow.Staged.badFamily
#print axioms JsProof.Test262.IteratorRegrow.Staged.endOnly
#print axioms JsProof.Test262.IteratorRegrow.Staged.wrongOrder
#print axioms JsProof.Test262.IteratorRegrow.Staged.missingEnd
#print axioms JsProof.Test262.IteratorRegrow.Staged.duplicatedEnd
#print axioms JsProof.Test262.IteratorRegrow.Staged.zeroed
