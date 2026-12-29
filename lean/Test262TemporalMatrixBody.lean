import Test262TemporalMatrixTable

/-!
The outer pattern supplies the receiver, argument and description.
The inner pattern supplies largestUnit and the expected numerical
fields. Compare the expected duration with the actual returned object
and require the inverse shift to recover the original second date.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open TemporalBoundary (Block block)
open TemporalDistance (Returns returns method)
open TemporalDay (unique)

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Case} {q : Row}
  {strict : Bool} {p : Program}
variable {s : Slot} {g : Env} {d : Amount} {msg : Message} {target : Object}

theorem Case.names (c : Context) (x : Case) : unique ((x.bindings c).map Prod.fst) := by
  unfold bindings
  dsimp only
  split <;> rfl

theorem Slot.names (s : Slot) (i : ObjectId) : unique ((s.bindings i).map Prod.fst) := by
  rfl

theorem exactAmount {call : Call} (h : Returns r c i j v z w a call d t b) :
    call.expected = d := by
  have eq := h.exactFields
  change [TemporalConstruct.Literal.integer call.expected.years,.integer call.expected.months,
    .integer call.expected.weeks,.integer call.expected.days,.integer 0,.integer 0,.integer 0,
    .integer 0,.integer 0,.integer 0] =
    [.integer d.years,.integer d.months,.integer d.weeks,.integer d.days,.integer 0,.integer 0,
    .integer 0,.integer 0,.integer 0,.integer 0] at eq
  have h₁ := (List.cons.inj eq).1
  have h₂ := (List.cons.inj (List.cons.inj eq).2).1
  have h₃ := (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).1
  have h₄ := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).2).1
  have fields (x y : Amount) (hy : x.years = y.years) (hm : x.months = y.months)
      (hw : x.weeks = y.weeks) (hd : x.days = y.days) : x = y := by
    cases x;cases y;cases hy;cases hm;cases hw;cases hd;rfl
  exact fields _ _ (TemporalConstruct.Literal.integer.inj h₁)
    (TemporalConstruct.Literal.integer.inj h₂) (TemporalConstruct.Literal.integer.inj h₃)
    (TemporalConstruct.Literal.integer.inj h₄)

structure Called (strict : Bool) (r : Host) (c : Context) (s : Slot) (e f : Env)
    (w : World S) (a : Calendars) (x : Case) (msg : Message) (message : Text)
    (t : World S) (b : Calendars) : Prop where
  one : e.read (.script strict) (key "one") = some (.object s.left)
  lookup : ∀ fn, Get fn w.heap s.left (key (method c.sub)) (.object s.left) 2
    (.normal (.object (r.member c.sub)),w.heap)
  resolved : TemporalBuiltin.Resolved strict w.heap r.root (r.member c.sub)
    (.method c.p.kind.family.name true (method c.sub))
  callable : r.calls (r.member c.sub) = true
  two : e.read (.script strict) (key "two") = some (.object s.right)
  unit : f.read (.script strict) (key "largestUnit") = some (.primitive (.text x.largest))
  call : Returns r c s.left s.right s.first s.second w a x.call x.expected t b
  back : Shift.Applied c.p.system c.p.kind s.first x.expected c.sub false (.normal s.second)
  month : c.p.kind = .yearMonth → x.expected.days = 0 ∧ x.expected.weeks = 0
  description : e.read (.script strict) (key "descr") = some (.primitive (.text s.row.description))
  text : message = msg.text s.row.description x.largest

theorem called (outer : Block strict target (s.bindings j) e)
    (inner : Block strict target (x.bindings c) f)
    (live : Live r c.p w) (src : Source r c s w a)
    (ok : ∃ d, TemporalDistance.evaluate c s.first s.second x.call = some d)
    (msg : Message) :
    ∃ text t b, Called strict r c s e f w a x msg text t b ∧ Extension w a t b := by
  obtain ⟨d,ok⟩ := ok
  obtain ⟨t,b,call,ex⟩ := returns live src.left src.right src.first src.second ok
  have eq : x.expected = d := exactAmount call
  subst d
  have back := call.recovers
  refine ⟨_,t,b,⟨(outer.read _ _ (.head _)).1,?_,live.resolved _ _,
    (live.operation _).2,(outer.read _ _ (.tail _ (.head _))).1,
    (inner.read _ _ ?_).1,call,back,?_,(outer.read _ _ (.tail _ (.tail _ (.head _)))).1,rfl⟩,ex⟩
  · intro fn
    obtain ⟨o,node,own⟩ := (live.operation c.sub).1
    exact ⟨_,Search.parent src.left.node rfl rfl (.own node own),Objects.Read.data⟩
  · unfold Case.bindings
    dsimp only
    split <;> exact .head _
  · intro ym
    have good := (Bool.and_eq_true_iff.mp back.amount).2
    rw [ym] at good
    exact of_decide_eq_true good

end JsProof.Test262.TemporalMatrix
