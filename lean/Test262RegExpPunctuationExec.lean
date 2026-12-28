import Test262RegExpPunctuationCtor

/-! Every fresh global constructor starts from zero. An earlier
duplicate is allowed to win. The match array still contains exactly
the requested one-unit string at index zero. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpPunctuation
open Objects
open Values (Text)
open Objects.RegExpPunctuation (punctuation singleton present)
open Strings.WordPattern (At)
open StringFlags (Realm)
open StringScripts (World getter)
open RegExpSweep (Live text)
open RegExpGlyph (Frame)
open RegExpContext (Invoked)
open RegExpSteps (ops)

structure Matched (r : Realm) (s : Text) (k u j : Nat) (w : Realm) : Prop where
  occurrence : At s k u
  result : ∃ i t a, Constructed r u i t ∧ w.scope = t.scope ∧
    Invoked (RegExpSweep.literal (singleton u) true).rule i .exec (.text s) t.heap
      (.normal (some j),w.heap) ∧
    (a : RegExpCore.Hit).start.index ≤ k ∧ a.full = text [u] ∧
    Live w.heap i a.stop.index ∧
    w.heap.node j = some (RegExpCore.array ops.arrayPrototype s 0 a)
  notNull : RegExpUnit.external (some j) ≠ Objects.Value.primitive .null
  zero : Get getter w.heap j (Assign.indexKey 0) (.object j) 3 (.normal (text [u]),w.heap)

set_option exponentiation.threshold 4096 in
theorem matched {r : Realm} (known : Frame r.heap) (valid : Strings.allowed s = true)
    (atIndex : At s k u) (ok : punctuation u = true) :
    ∃ j w, Matched r s k u j w ∧ Frame w.heap := by
  have started := construct known ok
  obtain ⟨a,earlier,full,selected⟩ := present atIndex
  obtain ⟨j,_,after,call,state,_,_,allocated,slots⟩ :=
    RegExpSweep.success started.after valid selected
  refine ⟨j,{(StringFlags.create r flags).2 with heap := after},⟨atIndex,
    ⟨_,_,a,started,rfl,call,earlier,full,state,allocated⟩,?_,?_⟩,state.known⟩
  · intro eq;cases eq
  · have first := slots.full
    rw [full] at first
    exact ⟨_,.own allocated first,.data⟩

end JsProof.Test262.RegExpPunctuation
