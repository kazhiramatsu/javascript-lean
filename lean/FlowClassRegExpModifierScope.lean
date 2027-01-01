import FlowClassRegExpModifierCompile

/-! Entered specifies the active flag slot, but not the rest of the
    scope. Recover the allocation and heap exactly, rebuilding untouched
    flags from the caller's actual scope. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpModifier.ModifierFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (check_effect assign assign_effect assigned)
open RegExpFault (ascii Input)
open RegExpSyntax (Chars)
open RegExpContext (Literal)
open StringFlags (Scope Realm original)
open RegExpContext.ContextFlow (heapCell Plan remember)
open RegExpConstructor (raw zero)

def scopeAfter (scope : Scope) (i : ObjectId) (flags : Text) : Scope :=
  {scope with slots := (i,flags) :: scope.slots}

theorem valid_string {ops : RegExpConstructor.Ops StringScripts.State} {h : World} {s : Text}
    (ran : RegExpConstructor.Converted ops h (.primitive (.text s)) (.normal s,h)) :
    Strings.allowed s = true :=
  Strings.allowed_iff.mpr (Strings.representable
    (ops := ops.strings) (h := h) (t := h) (v := .primitive (.text s))
    (RegExpConstructor.convert_iff.mpr ran))

theorem valid_options {ops : RegExpConstructor.Ops StringScripts.State} {h : World} (x : Input)
    (ran : RegExpConstructor.Converted ops h x.options (.normal x.code,h)) :
    Strings.allowed x.code = true := by
  rcases x with ⟨_,(_|s)⟩
  · rfl
  · exact valid_string (s := s) ran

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

end JsProof.Test262.RegExpModifier.ModifierFlow
