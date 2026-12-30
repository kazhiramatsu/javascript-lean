import Test262TemporalISOResolutionFields

/-!
Evaluate options as a second argument before entering the method. Get disambiguation and offset before overflow for zoned calls. Carry the clean inherited lookups and exact rejection policy separately from the field conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalISOResolution
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalPrecision (Pristine)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {i j fn : ObjectId} {q : Trial} {strict reject : Bool}

structure Context (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (f : Family)
    (w : World S) : Prop where
  realm : Global r e (site f) w
  parent : Clean r w
  options : Pristine r fn w

theorem Context.more (c : Context r e fn f w) (ext : w.extendsHeap t) :
    Context r e fn f t :=
  ⟨c.realm.preserved ext,c.parent.preserved ext,c.options.more ext⟩

abbrev initial (f : Family) := TemporalDurationReject.Example.world (site f)

theorem witness (f : Family) :
    Context TemporalDurationReject.Example.realm ⟨8,9⟩ 11 f (initial f) := by
  exact ⟨TemporalDurationReject.Example.global _,⟨{},rfl,rfl,fun _ => rfl⟩,
    ⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩

def setting : TemporalPrecision.Bag :=
  .literal [(.overflow,.primitive (.text (ascii "reject")))]

inductive OptionsMade (r : Realm) (fn : ObjectId) (w : World S) :
    Bool → Option ObjectId → World S → Prop where
  | omitted : OptionsMade r fn w false none w
  | literal : OptionsMade r fn w true (some w.heap.nodes.length)
      (w.push (setting.object r fn) none)

inductive Settings (w : World S) (f : Family) : Bool → Option ObjectId → Prop where
  | defaults : Settings w f false none
  | reject {id} :
      (f = .zonedDateTime →
        TemporalPrecision.Seen w id setting .disambiguation ∧
        TemporalPrecision.Seen w id setting .offset) →
      TemporalPrecision.Seen w id setting .overflow →
      setting.lookup .overflow = .primitive (.text (ascii "reject")) →
      Options.read false (ascii "reject") .overflow = .next →
      Settings w f true (some id)

theorem options (c : Context r e fn f w) (b : Bool) :
    ∃ id t, OptionsMade r fn w b id t ∧ w.extendsHeap t ∧ Settings t f b id := by
  cases b with
  | false => exact ⟨_,_,.omitted,World.unchanged _,.defaults⟩
  | true =>
    obtain ⟨_,node,_,ext⟩ := World.push_state w (setting.object r fn) none
    have see := TemporalPrecision.visible (b := setting) (c.options.more ext) node
    exact ⟨_,_,.literal,ext,.reject (fun _ => ⟨see _,see _⟩) (see _) rfl rfl⟩

end JsProof.Test262.TemporalISOResolution
