import Test262RegExpReplacementCall

/-! A reusable ToString rule for a fresh RegExp with inherited
toString, source and flags, in the absence of @@toPrimitive.
Use the same receiver and current heap in every step. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpStringCoercion
open Objects
open Values (Text)
open RegExpDisplay (Render)
open RegExpRecompile (Machine displayId)
open RegExpReplacementRendering (call callable display Displayed displayed)
open RegExpTemplate (text)
open StringScripts (State getter)

def library (r : Render) (m : Machine) : Strings.Ops State :=
  {StringScripts.operations with
    conversion.callable := callable none
    conversion.call := call r m none}

def hook := Symbols.Constant.toPrimitive.id

def available (m : Machine) (i : ObjectId) :=
  decide (search m.heap i (.symbol hook) 3 = some none) &&
    (RegExpRecompile.display i).check m.heap

def read (r : Render) (m : Machine) (i : ObjectId) : Option Text :=
  if available m i then display r m i else none

structure Read (r : Render) (m : Machine) (i : ObjectId) (x : Text) : Prop where
  absent : Get getter m.heap i (.symbol hook) (.object i) 3
    (.normal (.primitive .undef),m.heap)
  selected : (RegExpRecompile.display i).Read m.heap
  shown : Displayed r m i x
  coerce : Strings.Coerced (library r m) m.heap (.object i) .string
    (library r m).codec.asText (.normal x,m.heap)

theorem converted (ok : read r m i = some x) : Read r m i x := by
  unfold read at ok
  split at ok
  next route =>
    have out := displayed ok
    obtain ⟨_,_,_,_,_,bound⟩ := out
    obtain ⟨miss,hit⟩ := Bool.and_eq_true_iff.mp route
    have absent : Get getter m.heap i (.symbol hook) (.object i) 3
        (.normal (.primitive .undef),m.heap) :=
      ⟨_,search_iff.mpr (of_decide_eq_true miss),read_iff.mpr rfl⟩
    have selected := RegExpMatch.Lookup.read hit
    refine ⟨absent,selected,displayed ok,.value (x := text x) ?_ ?_⟩
    · change Conversion.Exotic.FromObject (library r m).conversion hook m.heap i (some .string) _
      refine .fallback (method:=.primitive .undef) (t:=m.heap) (get_iff.mp absent) rfl ?_
      refine .immediate (.called (v:=.object displayId)
        (out := (.normal (text x),m.heap)) (get_iff.mp selected) rfl ?_)
      change (display r m i).bind (fun s => some (Completion.normal (text s),m.heap)) = _
      rw [ok]
      rfl
    · change (if Strings.allowed x then some (Completion.normal x) else none) = _
      exact ite_eq_left bound
  next => cases ok

end JsProof.Test262.RegExpStringCoercion
