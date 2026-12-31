import Test262TemporalWallLimitRead

/-!
A guarded refusal records the weaker conclusion available from the draft and the stronger result when both neighboring probes are checked. The second comparison must copy its first operand before attempting to convert the string. Each member checks its receiver first.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWallLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Live Site Caught)
open TemporalRelativeReject (Method Action)
open WallLimit (Policy Boundary)
variable {S : Type} {w t v z : World S} {x : Text} {i j fn : ObjectId}
variable {strict : Bool} {r : Realm} {a : Action}
variable {s : Site} {p : Program} {policy : Policy} {ignore : Bool}
open TemporalBuiltin (Resolved)
open TemporalInvalid (New Ready Invoked)

structure Refusal (r : Realm) (w : World S) (s : Text) (ignore : Bool)
    (policy : Policy) (t : World S) : Prop where
  reading : ∃ y, (∀ host, WallLimit.Parsed host s ignore y) ∧ Boundary y.wall ∧
    ∀ ns, WallLimit.candidates y.wall ns →
      WallLimit.guarded y.wall policy ns = .range
  caught : Caught r w t
  preserve : w.extendsHeap t

theorem refuse (live : Live r s w) (ok : WallLimit.check ignore x = true)
    (p : Policy) : ∃ t, Refusal r w x ignore p t := by
  obtain ⟨y,lex,bounds⟩ := WallLimit.checked ok
  obtain ⟨_,caught,ext⟩ := TemporalInvalid.caught live
  exact ⟨_,⟨_,lex,bounds,fun _ h => bounds.guard _ h p⟩,caught,ext⟩

structure Member (strict : Bool) (r : Realm) (w : World S)
    (op : TemporalInvalid.Op) (a : Input) (x : Text) (z : World S) : Prop where
  approved : op = .equals ∨ op = .since ∨ op = .until
  trace : ∃ i t,
    Resolved strict w.heap r.root r.ctor (.ctor "ZonedDateTime") ∧
    New r w a i t ∧ Ready r t .zonedDateTime i ∧
    Resolved strict t.heap r.root r.fn (Site.target ⟨.zonedDateTime,op⟩) ∧
    Invoked r ⟨.zonedDateTime,op⟩ i x t .receiver t ∧ Refusal r t x false .compatible z

theorem member {op : TemporalInvalid.Op} {arg : Input} (strict : Bool)
    (h : Live r ⟨.zonedDateTime,op⟩ w) (good : supported op = true)
    (ctor : TemporalInvalid.appropriate .zonedDateTime arg = true)
    (ok : WallLimit.check false x = true) : ∃ z, Member strict r w op arg x z := by
  obtain ⟨i,t,init,ready,wt⟩ := TemporalInvalid.new_value r w ctor
  have live := h.preserved wt
  obtain ⟨z,refusal⟩ := refuse live ok .compatible
  have choice : op = .equals ∨ op = .since ∨ op = .until := of_decide_eq_true good
  have proto : op.proto = true := by rcases choice with rfl|rfl|rfl <;> rfl
  have other : op ≠ .toZonedDateTime := by rcases choice with rfl|rfl|rfl <;> decide
  exact ⟨_,choice,⟨_,_,TemporalBuiltin.resolved strict (.ctor h.first),init,ready,
    live.resolved strict,.receiver proto other (ready.method live proto)
      (TemporalInvalid.enters (s:=⟨.zonedDateTime,op⟩) ready _),refusal⟩⟩

def compareSite : Site := ⟨.zonedDateTime,.compare⟩

def Compare (strict : Bool) (r : Realm) (w : World S) (arg : Input) (x : Text) (z : World S) :=
  ∃ i t u v, Resolved strict w.heap r.root r.ctor (.ctor "ZonedDateTime") ∧
    New r w arg i t ∧ Resolved strict t.heap r.root r.fn compareSite.target ∧
    Invoked r compareSite i x t (.compare true .bound) t ∧ Refusal r t x false .compatible u ∧
    Resolved strict u.heap r.root r.fn compareSite.target ∧
    Invoked r compareSite i x u (.compare false .bound) v ∧ Refusal r v x false .compatible z

theorem compare {arg : Input} (strict : Bool) (h : Live r compareSite w)
    (ctor : TemporalInvalid.appropriate .zonedDateTime arg = true)
    (ok : WallLimit.check false x = true) : ∃ z, Compare strict r w arg x z := by
  obtain ⟨i,t,init,ready,wt⟩ := TemporalInvalid.new_value r w ctor
  have ht := h.preserved wt
  obtain ⟨u,first⟩ := refuse ht ok .compatible
  have hu := ht.preserved first.preserve
  have atU := ready.preserved first.preserve
  obtain ⟨v,copy,uv⟩ := TemporalInvalid.before false atU
  obtain ⟨z,second⟩ := refuse (hu.preserved uv) ok .compatible
  exact ⟨_,_,_,_,_,TemporalBuiltin.resolved strict (.ctor h.first),init,ht.resolved strict,
    .compare rfl .ref ready .first,first,hu.resolved strict,.compare rfl .ref atU copy,second⟩

end JsProof.Test262.TemporalWallLimit
