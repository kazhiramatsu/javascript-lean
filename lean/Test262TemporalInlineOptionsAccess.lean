import Test262TemporalInlineOptionsArguments

/-!
Derive the ordered argument reads from the calculation. Input records
are allocated afresh in the caller's heap on each pass through the Script.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)

variable {s : Subject} {a : Arguments} {o : Outcome} {b : Bag} {f : Family}
variable {p : Program} {z : Row} {x : Input} {v : Payload} {h : Bool}
variable {S : Type} {r : Realm} {w t u : World S} {i j n : ObjectId}
variable {func k : ObjectId} {form : Form} {fields : List Field}

theorem prepared {y : World S} (obj : Supplied r func form u k y) (parents : Parents r func w)
    (wu : w.extendsHeap u) (yt : y.extendsHeap t) (args : Inputs r func form w i k s a t) :
    Prepared r func form w i k s a t := by
  refine ⟨args,settingsRead s obj (parents.keep wu) yt,(yt.2 _ _ obj.own).1,?_,
    World.append wu (World.append obj.kept yt)⟩
  cases eq : w.heap.node k with
  | none => rfl
  | some o =>
    have bad := (wu.2 _ _ eq).1
    rw [obj.fresh] at bad
    cases bad

theorem inputs (ctx : Context r s i w) (parents : Parents r func w) (allowed : Allowed form)
    (proof : Calculation s a o) : ∃ k t, Prepared r func form w i k s a t := by
  cases proof with
  | @fromBag f xs v valid =>
    obtain ⟨j,u,bag,stored,e⟩ := TemporalTypes.made r w xs
    obtain ⟨k,t,obj⟩ := supply r func u allowed
    have now := stored.preserved obj.kept
    have clean := ctx.clean.preserved (World.append e obj.kept)
    exact ⟨k,t,prepared obj parents e (World.unchanged _)
      (.factory bag obj now (TemporalTypes.access now clean valid.converted))⟩
  | @method x op xs src v eq done =>
    obtain ⟨j,u,bag,stored,e⟩ := TemporalTypes.made r w xs
    obtain ⟨k,y,obj⟩ := supply r func u allowed
    obtain ⟨site,first,second⟩ := method eq
    have wy := World.append e obj.kept
    have env : TemporalDefault.Env r src y i j := by
      refine ⟨?_,?_,ctx.clean.preserved wy,?_⟩
      · rw [first]; exact ctx.subject.later wy
      · rw [second]; exact stored.preserved obj.kept
      · rw [site]; exact ctx.global.preserved wy
    obtain ⟨l,t,args,later⟩ := TemporalDefault.prepared env done
    exact ⟨k,t,prepared obj parents e later (.method eq bag obj args)⟩
  | @utc x d t v eq _ =>
    obtain ⟨k,u,obj⟩ := supply r func w allowed
    have slot : Slot r u i (some (.instanceOf x)) := ctx.subject.later obj.kept
    exact ⟨k,u,prepared obj parents (World.unchanged _) (World.unchanged _)
      (.utc obj (slot.value eq).1)⟩
  | @compare a b n fst snd _ =>
    obtain ⟨j,u,obj1,first,e⟩ := TemporalTypes.made r w a
    obtain ⟨l,v,obj2,second,h⟩ := TemporalTypes.made r u b
    obtain ⟨k,y,obj⟩ := supply r func v allowed
    have ex := World.append e h
    have clean := ctx.clean.preserved (World.append ex obj.kept)
    obtain ⟨z,one,yz⟩ := TemporalTypes.toDuration (first.preserved (World.append h obj.kept))
      clean fst.valid
    obtain ⟨t,two,zt⟩ := TemporalTypes.toDuration (second.preserved (World.append obj.kept yz))
      (clean.preserved yz) snd.valid
    exact ⟨k,t,prepared obj parents ex (World.append yz zt) (.compare obj1 obj2 obj one two)⟩

end JsProof.Test262.TemporalInlineOptions
