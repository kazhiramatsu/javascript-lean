import Test262TemporalRoundOptions

/-!
A fixed offset is kept next to the UTC epoch coordinate of a zoned
receiver. Only a canonical hour and minute offset or UTC is accepted.
The descriptor and brand checks use the actual receiver identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalRound
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean Visible fieldKey)
open TemporalConstruct (Input Literal)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

variable {S : Type} {w v z : World S} {r : Realm} {i j : ObjectId} {f : Family}
  {m : Mode} {u : Objects.Temporal.Options.Measure} {strict : Bool}

structure Point where
  payload : Payload
  offset : Int := 0
  deriving Repr, Lean.ToExpr

def fixed : Text → Option Int
  | [h,a,b,58,c,d] => ISO.numericOffset [h,a,b,58,c,d]
  | z => if z = ascii "UTC" then some 0 else none

def convert (x : Input) : Option Point :=
  match x.family,x.args with
  | .zonedDateTime,[.big n,.text z] => do
    let s ← fixed z
    return ⟨.zonedUTC n,s⟩
  | .zonedDateTime,[.big n,.text z,.text cal] => do
    guard (z = ascii "UTC" ∧ cal = ascii "iso8601")
    return ⟨.zonedUTC n,0⟩
  | .zonedDateTime,_ => none
  | _,_ => x.evaluate.map (fun p => ⟨p,0⟩)

def prepare (x : Input) : Option Point := do
  guard (x.args.all Literal.safe)
  let p ← convert x
  guard (decide (p.payload.family = x.family) && p.payload.valid)
  return p

structure Converted (x : Input) (p : Point) : Prop where
  arguments : ∀ a, a ∈ x.args → a.Exact
  conversion : convert x = some p
  family : p.payload.family = x.family
  valid : p.payload.valid = true

variable {x : Input} {p : Point}

theorem converted (ok : prepare x = some p) : Converted x p := by
  obtain ⟨_,args,next⟩ := unpack ok
  obtain ⟨_,eq,more⟩ := unpack next
  obtain ⟨_,good,hit⟩ := unpack more
  cases hit
  obtain ⟨fam,valid⟩ := Bool.and_eq_true_iff.mp (guarded good)
  exact ⟨TemporalConstruct.exact_args (guarded args),eq,of_decide_eq_true fam,valid⟩

structure Held (r : Realm) (w : World S) (p : Point) (i : ObjectId) : Prop where
  ready : Ready r w p.payload.family i
  slot : w.internal i = some p.payload

theorem Held.more (h : Held r w p i) (ext : w.extendsHeap z) : Held r z p i := by
  obtain ⟨v,_,_,_,node⟩ := h.ready
  exact ⟨h.ready.preserved ext,(ext.2 _ _ node).2.trans h.slot⟩

def Created (r : Realm) (w : World S) (p : Point) (i : ObjectId) (z : World S) :=
  w.create r.prototype p.payload = some (i,z) ∧ w.Created r.prototype p.payload i z

theorem create (r : Realm) (w : World S) (ok : p.payload.valid = true) :
    ∃ i z, Created r w p i z ∧ Held r z p i ∧ w.extendsHeap z := by
  obtain ⟨i,z,init,valid,fresh,node,slot,rest⟩ := World.created w r.prototype ok
  exact ⟨i,z,⟨init,valid,fresh,node,slot,rest⟩,⟨⟨_,slot,rfl,valid,node⟩,slot⟩,rest.2.2⟩

end JsProof.Test262.TemporalRound
