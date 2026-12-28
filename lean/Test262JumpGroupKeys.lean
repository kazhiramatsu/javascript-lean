import Test262JumpGroupBody
import Test262TryForInLaws
import Test262ForInOrderSetup

/-!
The static x,y,z literal has its ordinary Object prototype. Hand the complete enumeration to the existing Visit proof, then route each continuing transfer before any further key lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpGroup
open Values (Text)
open GeneratorMeta (num ascii unpack repack)
open Objects.ForIn (start Walk still)

def keys := [ascii "x",ascii "y",ascii "z"]

def heap := ForInOrder.initial {own :=
  [(ascii "x",num 0),(ascii "y",num 0),(ascii "z",num 0)]}

theorem enumeration : Walk still heap (start 0) keys heap :=
  Objects.ForIn.sound (fuel := 16) rfl

def byKey (target : String) (msg : Text) (ls : List String) : TryForIn.Body State Atom :=
  fun key s => TryLoop.adapt ls (increment target msg) {s with key := some key}

def keyLoop (target : String) (msg : Text) : Item := fun ls s => do
  let r ← TryForIn.complete (byKey target msg ls) keys .undef s
  pure r.outcome

def Visited (target : String) (msg : Text) (ls : List String) (s : State) (out : Out) :=
  ∃ ks e, TryForIn.Visit heap (byKey target msg ls) (start 0) .undef s ⟨ks,e,out.2⟩ ∧
    ks.Nodup ∧ (∃ tail, keys = ks ++ tail) ∧ finish ls e = out.1

theorem keys_iff {target msg ls s out} :
    wrap ls (keyLoop target msg) [] s = some out ↔ Visited target msg ls s out := by
  obtain ⟨r,t⟩ := out
  rw [wrapped_iff,List.nil_append]
  constructor
  · rintro ⟨e,ran,closed⟩
    obtain ⟨⟨ks,done⟩,all,eq⟩ := unpack ran
    cases eq
    have walk := (TryForIn.visit_iff enumeration).mp all
    exact ⟨ks,e,walk,walk.distinct.1,walk.initial_segment enumeration,closed⟩
  · rintro ⟨ks,e,walk,_,_,closed⟩
    exact ⟨e,repack ((TryForIn.visit_iff enumeration).mpr walk) rfl,closed⟩

theorem all_keys {target ls} (known : target ∈ ls) (msg : Text) (s : State) :
    wrap ls (keyLoop target msg) [] {s with count := 0} =
      some (.normal (some (.number 2)),{s with count := 3,key := some (ascii "z")}) := by
  let init := {s with count := 0}
  let first := {s with count := 1,key := some (ascii "x")}
  let second := {s with count := 2,key := some (ascii "y")}
  let last := {s with count := 3,key := some (ascii "z")}
  apply wrapped_iff.mpr
  refine ⟨.normal (some (.number 2)),?_,normal _ _⟩
  have hit : TryForIn.complete (byKey target msg ls) keys .undef init =
      some ⟨keys,.normal (some (.number 2)),last⟩ := by
    unfold keys
    rw [TryForIn.complete]
    refine repack (continues known msg _ (show 1 ≤ 2^53 by decide)) ?_
    change (do
      let r ← TryForIn.complete (byKey target msg ls) [ascii "y",ascii "z"] (.number 0) first
      pure (r.cons (ascii "x"))) = _
    refine repack (x := ⟨[ascii "y",ascii "z"],.normal (some (.number 2)),last⟩) ?_ rfl
    rw [TryForIn.complete]
    refine repack (continues known msg _ (show 2 ≤ 2^53 by decide)) ?_
    change (do
      let r ← TryForIn.complete (byKey target msg ls) [ascii "z"] (.number 1) second
      pure (r.cons (ascii "y"))) = _
    refine repack (x := ⟨[ascii "z"],.normal (some (.number 2)),last⟩) ?_ rfl
    rw [TryForIn.complete]
    exact repack (continues known msg _ (show 3 ≤ 2^53 by decide)) rfl
  exact repack hit rfl

end JsProof.Test262.JumpGroup
