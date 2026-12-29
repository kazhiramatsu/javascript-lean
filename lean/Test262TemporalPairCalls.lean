import Test262TemporalPairLocals

/-!
Each destructuring supplies the arguments of one helper call. Resolve
the builtin at the point of use, including after the first call has
extended the heap. The created duration is the value of result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalBoundary (Block NewSpan)
open TemporalDistance (Returns returns method)
open TemporalDay (unique)

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {target : Object} {unit : Text} {g : Env}

theorem Slot.names (s : Slot) : unique (s.bindings.map Prod.fst) := by rfl

structure Called (strict : Bool) (r : Host) (c : Context) (s : Slot) (e : Env)
    (w : World S) (a : Calendars) (unit : Text) (x : Sample)
    (i : ObjectId) (t : World S) (b : Calendars) : Prop where
  one : e.read (.script strict) (key "one") = some (.object s.left)
  lookup : ∀ fn, Get fn w.heap s.left (key (method c.sub)) (.object s.left) 2
    (.normal (.object (r.member c.sub)),w.heap)
  resolved : TemporalBuiltin.Resolved strict w.heap r.root (r.member c.sub)
    (.method c.p.kind.family.name true (method c.sub))
  callable : r.calls (r.member c.sub) = true
  two : e.read (.script strict) (key "two") = some (.object s.right)
  call : Returns r c s.left s.right s.first s.second w a (x.call unit) x.amount t b
  duration : ∃ u, NewSpan r.prior x.amount u i t
  back : Shift.Applied c.p.system c.p.kind s.first x.amount c.sub false (.normal s.second)
  monthOnly : c.p.kind = .yearMonth → x.amount.days = 0 ∧ x.amount.weeks = 0

theorem called (outer : Block strict target s.bindings e)
    (live : Live r c.p w) (src : Source r c s w a)
    (ok : ∃ d, TemporalDistance.evaluate c s.first s.second (x.call unit) = some d) :
    ∃ i t b, Called strict r c s e w a unit x i t b ∧ Extension w a t b := by
  obtain ⟨d,ok⟩ := ok
  obtain ⟨t,b,call,ex⟩ := returns live src.left src.right src.first src.second ok
  have eq : x.amount = d := TemporalMatrix.exactAmount call
  subst d
  have back := call.recovers
  obtain ⟨_,_,_,u,_,i,_,_,_,_,_,_,_,_,_,_,span,_⟩ := call.entered
  refine ⟨i,t,b,⟨(outer.read _ _ (.head _)).1,?_,live.resolved _ _,
    (live.operation _).2,(outer.read _ _ (.tail _ (.head _))).1,
    call,⟨u,span⟩,back,?_⟩,ex⟩
  · intro fn
    obtain ⟨o,node,own⟩ := (live.operation c.sub).1
    exact ⟨_,Search.parent src.left.node rfl rfl (.own node own),Objects.Read.data⟩
  · intro ym
    have good := (Bool.and_eq_true_iff.mp back.amount).2
    rw [ym] at good
    exact of_decide_eq_true good

end JsProof.Test262.TemporalPair
