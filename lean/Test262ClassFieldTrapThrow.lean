import Test262ClassFieldTrapDerived

/-!
The throwing trap constructs the harness error after allocating its
descriptor argument. The result has to match the constructor expected by
assert.throws. An unsupported invocation, unrelated exception or failed
superclass construction is insufficient.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

variable {c : Context} {h t w : World} {r : Route} {fs : List Field}

def trap (fs : List Field) : Option World := do
  let ⟨_,.literal d⟩::_ := fs | none
  let (_,_,r,t) ← start false
  guard (decide (ObjectBox.read t r.handler (key "defineProperty") = some (.object r.fn) ∧
    ObjectBox.callable t r.fn = true))
  let u := (attributes t (.full (.fresh (.primitive d)))).2
  let (.throwValue e,w) ← CompoundAccess.raiseError .harness u | none
  guard (SuperErrors.byConstructor w e "Test262Error")
  return w

def Raised (fs : List Field) (w : World) :=
  ∃ name d rest c h r t e,
    fs = ⟨name,.literal d⟩ :: rest ∧ Started false c h r t ∧
    CompoundAccess.raiseError .harness (attributes t (.full (.fresh (.primitive d)))).2 =
      some (.throwValue e,w) ∧
    Thrown r t (key name) (.primitive d) e w ∧
    fillVia (r.hooks none) init r.receiver t (fs.map Field.pending) = some (.throwValue e,w) ∧
    run c none fs h = (.initializer r (.exception e),w) ∧
    SuperErrors.byConstructor w e "Test262Error" = true

theorem trap_iff : trap fs = some w ↔ Raised fs w := by
  constructor
  · intro done
    cases fs with
    | nil => cases done
    | cons f rest =>
      obtain ⟨name,initializer⟩ := f
      cases initializer with
      | freeze => cases done
      | literal d =>
        obtain ⟨⟨c,h,r,t⟩,setup,done⟩ := unpack done
        obtain ⟨_,entry,done⟩ := unpack done
        obtain ⟨⟨result,_⟩,failure,done⟩ := unpack done
        cases result with
        | normal | typeError => cases done
        | throwValue e =>
          obtain ⟨_,check,done⟩ := unpack done
          cases done
          have built := start_iff.mp setup
          have ready : Ready r t := by unfold Ready; exact of_decide_eq_true (guarded entry)
          obtain ⟨raised,failed⟩ := thrown (k := key name) built.2.2.1 ready failure
          let first := Field.mk name (.literal d)
          have bad : fillVia (r.hooks none) init r.receiver t ((first::rest).map Field.pending) =
              some (.throwValue e,w) :=
            ClassDefinition.skip_after_trap (start := init) (p := first.pending)
              (ps := rest.map Field.pending) rfl failed
          exact ⟨_,_,_,_,_,_,_,_,rfl,built,failure,raised,bad,built.abrupt bad,guarded check⟩
  · rintro ⟨_,_,_,_,_,_,_,_,rfl,built,failed,⟨_,_,ready,_⟩,_,_,check⟩
    unfold Ready at ready
    exact repack (start_iff.mpr built) (repack (x := ()) (by rw [decide_eq_true ready];rfl)
      (repack failed (repack (x := ()) (by rw [check];rfl) rfl)))
end JsProof.Test262.ClassFieldTrap
