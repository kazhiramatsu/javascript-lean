import Test262TypedArrayUpdateDetachPoint

/-! The success case of a definition must validate the live index
before detachment. A direct assignment skips that preliminary check.
After conversion neither path can write bytes on a detached buffer. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdateDetach
open Objects
open TypedArrayWrite (State Layout Converted setIndexed defineIndexed)
open TypedArrayUpdate (Image Mirrors)
open TypedArrayIndex (Valid Classified)

def converting : Objects.Properties.Fields := {value := some (.object 2)}

inductive Caused (c : Layout) (s : State Bool) : Trigger → Option Descriptor → Prop where
  | explicit : Captured c s src saved → Caused c s (.explicit src) saved
  | set : Converted (hook v mark) c s (.object 2) (.normal d,off s mark) →
      (∀ call : Calls Bool, setIndexed (hook v mark) call c s key (.object 2) (.object c.id) =
        some (.normal true,off s mark)) →
      Caused c s (.conversion false key v mark true) none
  | define : Classified key (.numeric n) → Valid (c.record s) n i →
      Converted (hook v mark) c s (.object 2) (.normal d,off s mark) →
      defineIndexed (hook v mark) c s key converting = some (.normal true,off s mark) →
      Caused c s (.conversion true key v mark true) none

variable {a : Image} {c : Layout} {s : State Bool}

theorem skipped (missing : ∀ i, ¬Valid (c.record s) n i)
    (tag : Classified key (.numeric n)) (v : Values.Datum) (mark : Bool) :
    defineIndexed (hook v mark) c s key converting = some (.normal false,s) :=
  TypedArrayWrite.define_iff.mpr ⟨n,tag,.invalid missing⟩

theorem drains (cast : Converted (hook v mark) c s (.object 2) (.normal d,off s mark))
    (tag : Classified key (.numeric n)) (call : Calls Bool) :
    setIndexed (hook v mark) call c s key (.object 2) (.object c.id) =
      some (.normal true,off s mark) :=
  TypedArrayWrite.indexed_iff.mpr ⟨n,tag,.same rfl (TypedArrayWrite.after_detach cast rfl n)⟩

theorem caused {trigger : Trigger} (ok : Mirrors a c s)
    (prepared : trigger.prepare a = some saved) : Caused c s trigger saved := by
  cases trigger with
  | explicit src => exact .explicit (captured ok prepared)
  | conversion definition key v mark expected =>
    obtain ⟨n,route,tail⟩ := Assign.bind_some_iff.mp prepared
    obtain ⟨result,scalar,rest⟩ := Assign.bind_some_iff.mp tail
    cases result with
    | throwValue | typeError => cases rest
    | normal d =>
      dsimp only at rest
      split at rest
      · rename_i yes
        obtain ⟨expected,required⟩ := yes
        cases expected;cases rest
        have tag := TypedArrayUpdate.numeric_iff.mp route
        rw [ok.agrees] at scalar
        have cast : Converted (hook v mark) c s (.object 2) (.normal d,off s mark) :=
          .scalar rfl scalar
        cases definition with
        | false => exact .set cast (drains cast tag)
        | true =>
          obtain ⟨i,found⟩ := TypedArrayUpdate.present (required rfl)
          have valid := ok.valid.mp found
          have wrote := TypedArrayWrite.after_detach cast rfl n
          exact .define tag valid cast (TypedArrayWrite.define_iff.mpr
            ⟨n,tag,.value valid ⟨rfl,rfl,rfl,rfl⟩ rfl wrote⟩)
      · cases rest

end JsProof.Test262.TypedArrayUpdateDetach
