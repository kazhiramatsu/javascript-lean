import FlowClassRegExpFoldCompile

/-! The old predicate fixes the allocated slot and resulting heap.
    Replay determines the rest of the table from the preceding scope. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpFold.FoldFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open StringFlags (Realm Scope original)
open RegExpModifier (Source canEnter ctorName proto Query accessor Case initial)
open RegExpModifier.ModifierFlow (in_alphabet pattern_ascii extract valid_string valid_options
  scopeAfter property getter_effect accept)
open RegExpContext.ContextFlow (heapCell Plan)
open RegExpMatch.AccessFlow (check_effect)
open Values (Text Datum)
open RegExpFault (Input)
open RegExpSyntax (Chars)

theorem permitted {r s p i u} (e : Entered r s p i u) : canEnter r.heap s = true := by
  obtain ⟨_,_,_,pat,opts,_,_⟩ := e.initialized
  have global : (!s.construct || ctorName.check r.heap) = true := by
    cases g : s.construct
    · rfl
    · exact RegExpMatch.AccessFlow.checked.mpr (e.constructorRead g).1
  rw [canEnter,global,RegExpMatch.AccessFlow.checked.mpr e.prototype,
    valid_string pat,valid_options s.x opts]
  rfl

theorem reconstruct {r s p i u} (e : Entered r s p i u) (scope : Scope) :
    createRx {r with scope := scope} s =
      some (p,i,⟨u.heap,scopeAfter scope i s.x.code⟩) := by
  obtain ⟨h,fresh,_,_,_,compiled,set⟩ := e.initialized
  have write := Objects.set_iff.mp set
  have overwrite := RegExpConstructor.set_zero r.heap StringFlags.prototype StringScripts.getter 2
  dsimp only at overwrite
  rw [fresh] at overwrite
  have finish := Objects.set_iff.mp overwrite
  rw [finish] at write
  have heap := congrArg Prod.snd (Option.some.inj write)
  have id := congrArg Prod.fst fresh
  dsimp only at heap id
  rw [createRx,ite_eq_left (permitted e),compile_iff.mpr compiled,← heap,← id]
  rfl

end JsProof.Test262.RegExpFold.FoldFlow
