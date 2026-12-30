import Test262UsingShadowRead
import Test262LexicalInitAccess

/-!
A declarative environment projection for each identifier. Removing the innermost link reveals the old slot; it need not undo any store update. Distinct addresses, depths, values, parent chains and Script strictness are quantified.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingShadow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open LexicalInit (Site Chain reserve initialized bind through access install)

def localSlot (i : Site) (x : V) (s : LexicalInit.Store) :=
  initialized i true x (reserve i true s)

structure Shadow (i j : Site) (outer inner : V) (s : LexicalInit.Store) (parent : Chain)
    (strict : Bool) (depth : Nat) : Prop where
  initial : install i outer (reserve i true s) = some (localSlot i outer s)
  visible : access strict (bind i true parent) .read (localSlot i outer s) =
    some (.ok outer,localSlot i outer s)
  nested : let old := localSlot i outer s
           install j inner (reserve j true old) = some (localSlot j inner old)
  hides : let saved := localSlot j inner (localSlot i outer s)
          access strict (through depth (bind j true (bind i true parent))) .read saved =
            some (.ok inner,saved)
  reveals : let saved := localSlot j inner (localSlot i outer s)
            access strict (bind i true parent) .read saved = some (.ok outer,saved)

theorem shadow {i j : Site} (other : j ≠ i) (outer inner s parent strict depth) :
    Shadow i j outer inner s parent strict depth := by
  let old := localSlot i outer s
  let current := localSlot j inner old
  have saved : LexicalInit.lookup i current = some ⟨true,.initialized outer⟩ :=
    (LexicalInit.outer_unchanged other true inner old).trans (LexicalInit.own ..)
  exact ⟨(LexicalInit.once i true outer .undef s).1,
    LexicalInit.ready (LexicalInit.found 0 i true parent) (LexicalInit.own ..) strict,
    (LexicalInit.once j true inner .undef old).1,
    LexicalInit.ready (LexicalInit.shadow depth j true parent i true) (LexicalInit.own ..) strict,
    LexicalInit.ready (LexicalInit.found 0 i true parent) saved strict⟩

def scope (x y : ObjectId) : Prop :=
  ∀ i j : Site, j ≠ i → ∀ s parent strict depth,
    Shadow i j (.object x) (.object y) s parent strict depth

theorem scope_ok (x y) : scope x y :=
  fun _ _ ne _ _ _ _ => shadow ne ..

def values (a : Slots ObjectId) (slots : Slots Name) : Slots ObjectId :=
  ⟨a.select slots.outerX,a.select slots.outerY,a.select slots.innerX,a.select slots.innerY⟩

structure Scopes (ids : Slots ObjectId) : Prop where
  x : scope ids.outerX ids.innerX
  y : scope ids.outerY ids.innerY

theorem scopes (ids) : Scopes ids := ⟨scope_ok _ _,scope_ok _ _⟩

end JsProof.Test262.UsingShadow
