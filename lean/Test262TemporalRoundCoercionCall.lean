import Test262TemporalRoundCoercionBag

/-!
Each invocation looks up round on the original instance before creating a fresh options object. Numeric conversion preserves earlier entries through either the assertion or the caught exception.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Enters MemberLookup)
open TemporalPrecision (Seen Bag)
open TemporalStepRound (Expected Matches matchesResult matched)
open TemporalRound (Point Held Created)
open TemporalCoercion (Context Provided Numeric InputCase casesInOrder Stopped)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalRoundUnits (Added)
open GeneratorMeta (V ascii key)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t u v z : World S}
  {i j k fn : ObjectId} {p : Point} {y : Payload} {c : InputCase}
  {strict : Bool} {x : V}
variable {a : Answers} {out : Except Fault Payload}

structure Call (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (p : Point) (i : ObjectId) (a : Answers) (c : InputCase)
    (w z : World S) : Prop where
  receiver : Held r w p i
  plan : order p.payload.family
  step : ∃ x u j v t out, Provided r w c x u ∧
    TemporalBuiltin.Resolved strict u.heap r.root r.fn p.site.target ∧
    r.calls r.fn = true ∧ MemberLookup r p.site u i ∧
    Added u ((options a x).object r fn) j v ∧
    Enters p.site v i [.object j] ∧ v.internal i = some p.payload ∧
    Before p.payload.family v j a x ∧ Numeric r v x c.number t c.events ∧
    Respond p a c out ∧ Finish r e p t j a x out z

theorem call (strict : Bool) (env : Context r e p.site fn w) (recv : Held r w p i)
    (reads : order p.payload.family) (ok : checkBoth p a = true) (c : InputCase) :
    ∃ z, Call strict r e fn p i a c w z ∧ w.extendsHeap z := by
  obtain ⟨x,u,provided,wu⟩ := TemporalCoercion.provide env c
  have live := (env.more wu).global.site
  have get := (recv.more wu).ready.method live rfl
  obtain ⟨fresh,node,absent,uv⟩ := World.push_state u ((options a x).object r fn) none
  have wv := World.append wu uv
  have current := recv.more wv
  have entered := TemporalInvalid.enters (s := p.site) current.ready [.object u.heap.nodes.length]
  have seen := TemporalPrecision.visible (env.more wv).clean node
  obtain ⟨t,converted,vt⟩ := TemporalCoercion.convert env provided uv
  obtain ⟨out,reply⟩ := respond ok c
  have wt := World.append wv vt
  obtain ⟨z,done,tz⟩ := finish (env.more wt) (vt.2 _ _ node).1 reply
  exact ⟨_,⟨recv,reads,_,_,_,_,_,_,provided,live.resolved strict,live.callable,get,
    ⟨fresh,⟨rfl,rfl⟩,node,absent⟩,entered,current.slot,
    ⟨fun _ => ⟨seen _,rfl,seen _,rfl⟩,seen _,rfl⟩,converted,reply,done⟩,World.append wt tz⟩

inductive Series (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (p : Point) (i : ObjectId) (a : Answers) : List InputCase → World S → World S → Prop where
  | done {w : World S} : Series strict r e fn p i a [] w w
  | step {w t z : World S} {c : InputCase} : Call strict r e fn p i a c w t →
      Series strict r e fn p i a cs t z →
      Series strict r e fn p i a (c::cs) w z

theorem series (strict : Bool) (h : Context r e p.site fn w) (recv : Held r w p i)
    (reads : order p.payload.family) (ok : checkBoth p a = true) (xs : List InputCase) :
    ∃ z, Series strict r e fn p i a xs w z ∧ w.extendsHeap z := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons c cs ih =>
    obtain ⟨t,head,wt⟩ := call strict h recv reads ok c
    obtain ⟨z,tail,tz⟩ := ih (h.more wt) (recv.more wt)
    exact ⟨_,.step head tail,World.append wt tz⟩

end JsProof.Test262.TemporalRoundCoercion
