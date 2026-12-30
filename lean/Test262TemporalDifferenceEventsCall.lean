import Test262TemporalDifferenceEventsCheck

/-!
The converted operand gets a fresh object on every call, including
the rejected retry. The difference calculation projects any unobserved
intermediate duration to its fields. It allocates the signed result as
a fresh object after the full field and option trace.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDifferenceEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open Options (Measure Field)
open Carry (Params Config)
open TemporalDisplayEvents (reads)
open TemporalFieldEvents (Fresh)
open TemporalTypes (CreatedDuration createDuration caught)
open TemporalBagEvents (RejectedNull)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t : World S} {id : ObjectId}
  {p : Program} {a : Payload} {cfg : Params} {q : Operand} {equal : Bool}

def Receiver (r : Realm) (p : Program) (a : Payload) (i : ObjectId) (w : World S) :=
  Ready r w p.site.family i ∧ w.internal i = some a

theorem Receiver.preserved (live : Receiver r p a id w) (grow : w.extendsHeap t) :
    Receiver r p a id t := by
  obtain ⟨_,_,_,_,node⟩ := live.1
  exact ⟨live.1.preserved grow,(grow.2 _ _ node).2.trans live.2⟩

def Start (r : Realm) (p : Program) (a : Payload) (id : ObjectId) (w : World S)
    (q : Operand) (b : Payload) (u : World S) :=
  Receiver r p a id w ∧ MemberLookup r p.site w id ∧ (∀ args, Enters p.site w id args) ∧
    Other p.site.family p.early q b ∧ ∃ j, Fresh r b w j u

theorem beginCall (live : Global r e p.site w) (recv : Receiver r p a id w)
    {b} (ok : Other p.site.family p.early q b) :
    ∃ u, Start r p a id w q b u ∧ w.extendsHeap u := by
  have proto : p.site.op.proto = true := by unfold Program.site; cases p.since <;> rfl
  obtain ⟨j,u,make,state⟩ := w.created r.prototype (v := b) ok.valid.2
  exact ⟨_,⟨recv,recv.1.method live.site proto,TemporalInvalid.enters recv.1,
    ok,j,make,state⟩,state.2.2.2.2.2.2⟩

def First (r : Realm) (p : Program) (a : Payload) (cfg : Params) (id : ObjectId)
    (w : World S) (q : Operand) (equal : Bool) (j : ObjectId) (t : World S) :=
  ∃ b d u plan out, Start r p a id w q b u ∧
    Options.readOrder .difference p.site.family = some plan ∧
    TemporalBagEvents.run p.options (reads plan) p.early = some (out,p.early ++ p.later) ∧
    Difference p.since cfg a b d ∧ (equal = true → a = b ∧ d = ({} : Duration)) ∧
    CreatedDuration r u d j t

theorem first (live : Global r e p.site w) (recv : Receiver r p a id w)
    (opt : Resolved p.site.family p.options p.later cfg) (ev : Report p a cfg q equal) :
    ∃ j t, First r p a cfg id w q equal j t ∧ w.extendsHeap t := by
  obtain ⟨b,d,input,computation,matchEq⟩ := ev.made
  obtain ⟨u,start,wu⟩ := beginCall live recv input
  obtain ⟨plan,out,order,run⟩ := opt.afterPrefix p.early
  obtain ⟨j,t,made,ut⟩ := createDuration r u computation.valid
  exact ⟨j,t,⟨b,d,u,plan,out,start,order,run,computation,matchEq,made⟩,World.append wu ut⟩

def Retry (r : Realm) (e : TypeErrorInfo) (p : Program) (a : Payload)
    (id : ObjectId) (w t : World S) :=
  ∃ b u, Start r p a id w p.first b u ∧ RejectedNull u ∧ Caught r e u t .type

theorem retry (live : Global r e p.site w) (recv : Receiver r p a id w)
    (ev : Evaluation p a cfg) :
    ∃ t, Retry r e p a id w t ∧ w.extendsHeap t := by
  obtain ⟨b,_,other,_⟩ := ev.first.made
  obtain ⟨u,start,wu⟩ := beginCall live recv other
  obtain ⟨t,fault,ut⟩ := caught (live.preserved wu) .type
  exact ⟨t,⟨b,u,start,(Options.type_gate _).mp rfl,fault⟩,World.append wu ut⟩

end JsProof.Test262.TemporalDifferenceEvents
