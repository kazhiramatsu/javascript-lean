import Test262TemporalOrdinalReceiver

/-!
Call a branded receiver with an ISO string or a real Duration
object. The options object is allocated in the arrow body. Get on
the prototype and the overflow read are independent of case labels.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOrdinal
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMerge (options)
variable {S : Type} {r : Host} {p : Program} {v : DateValue} {d : Amount}
  {w t u : World S} {i j : ObjectId} {a : Calendars} {strict : Bool}

inductive Converted (r : Host) (p : Program) (w : World S) : V → Amount → Prop where
  | iso {d : Amount} (ok : Parsed p.period d) : Converted r p w (.primitive (.text p.period)) d
  | stored {j : ObjectId} {d : Amount} (ok : Span r d w j) : Converted r p w (.object j) d

structure Rejected (strict : Bool) (r : Host) (p : Program) (v : DateValue) (d : Amount)
    (w : World S) (a : Calendars) (i : ObjectId) (arg : V) (t : World S) : Prop where
  receiver : Holds r p v w a i
  link : TemporalBuiltin.Resolved strict w.heap r.root (r.op p.sub)
    (.method p.params.kind.family.name true (TemporalBoundary.Parser.method p.sub))
  lookup : ∀ fn, Get fn w.heap i (key (TemporalBoundary.Parser.method p.sub)) (.object i) 2
    (.normal (.object (r.op p.sub)),w.heap)
  call : ∃ opt u,
    opt = w.heap.nodes.length ∧ u = w.push (options r.base) none ∧ OptionAt r.base u opt ∧
    (∀ next : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
      enter u.slots (.require p.params.kind.family) (.object i) [arg,.object opt] u.heap next =
        next i [arg,.object opt] u.heap) ∧
    Converted r p u arg d ∧ (∀ fn, Get fn u.heap opt (key "overflow") (.object opt) 1
      (.normal (str "reject"),u.heap)) ∧
    Missing p.params v p.sub d ∧ TemporalTypes.Caught r.base r.typeError u t .range
  kept : w.extendsHeap t

theorem rejected (strict : Bool) (live : Live r p.params w) (h : Holds r p v w a i)
    {arg : V} (conv : Converted r p w arg d) (miss : Missing p.params v p.sub d) :
    ∃ t, Rejected strict r p v d w a i arg t := by
  let opt := w.heap.nodes.length
  let u := w.push (options r.base) none
  obtain ⟨_,node,slot,ex⟩ := w.push_state (options r.base) none
  have obj : OptionAt r.base u opt := ⟨node,slot⟩
  have step : Converted r p u arg d := by
    cases conv with
    | iso proof => exact .iso proof
    | stored span => exact .stored (span.keep ex)
  obtain ⟨t,caught,kept⟩ := TemporalTypes.caught (live.keep ex).fields.live.global .range
  refine ⟨t,h,(live.resolved strict p.sub).1,?_,
    ⟨opt,u,rfl,rfl,obj,?_,step,obj.read,miss,caught⟩,World.append ex kept⟩
  · intro fn
    obtain ⟨o,node,own⟩ := (live.method p.sub).1
    exact ⟨_,Search.parent h.node rfl rfl (.own node own),Objects.Read.data⟩
  · intro next
    exact accepted (h.keep ex).brand _ _ _

end JsProof.Test262.TemporalOrdinal
