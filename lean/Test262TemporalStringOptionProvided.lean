import Test262TemporalStringOptionContext

/-!
A partial record in the first argument is evaluated afresh on each
call. Its accesses are preserved after allocation of the options object.
The UTC argument is a primitive. A bound Duration is handled separately.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

variable {S : Type} {r : Realm} {w t u : World S}

structure Clear (r : Realm) (w : World S) : Prop where
  options : TemporalOptions.Clean r w
  fields : TemporalTypes.Clean r w

theorem Clear.preserved (h : Clear r w) (ext : w.extendsHeap t) : Clear r t :=
  ⟨h.options.preserved ext,h.fields.preserved ext⟩

def Test.literal : Test → Option InputArg
  | .change arg _ => some arg
  | _ => none

inductive Provided (r : Realm) (w : World S) (f : Family) :
    Option InputArg → List V → World S → Prop where
  | none : Provided r w f none [] w
  | utc : Provided r w f (some .utc) [.primitive (.text (ascii "UTC"))] w
  | fields {k n j u} : TemporalTypes.Made r w (record k n) j u →
      TemporalTypes.Stored r (record k n) j u →
      (∀ t : World S, u.extendsHeap t →
        TemporalTypes.Access t j (record k n) (TemporalTypes.order true f) .proceed) →
      Provided r w f (some (.fields k n)) [.object j] u

theorem provide {test : Test} {f : Family} (ctx : Clear r w) (ok : test.admits f) :
    ∃ args t, Provided r w f test.literal args t ∧ w.extendsHeap t := by
  cases test with
  | change arg _ =>
    cases arg with
    | utc => exact ⟨_,_,.utc,World.unchanged _⟩
    | fields k n =>
      obtain ⟨i,u,made,held,wu⟩ := TemporalTypes.made r w (record k n)
      refine ⟨_,_,.fields made held ?_,wu⟩
      intro t ut
      exact TemporalTypes.access (held.preserved ut)
        (ctx.fields.preserved (World.append wu ut)) ok
  | add | pair | total | display | period | round => exact ⟨_,_,.none,World.unchanged _⟩

end JsProof.Test262.TemporalStringOption
