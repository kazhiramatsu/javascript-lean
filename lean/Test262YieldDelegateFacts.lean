import Test262YieldDelegateComplete

/-!
Local control laws, quantified over all heaps and replies. In particular IteratorClose receives normal completion here. Failure of the cleanup itself wins, and an object result is never inspected for done or value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

theorem Trace.length {host : Host S} {h p r} (a : Trace host h p r) :
    r.events.length ≤ p.height := by
  induction a with
  | @stop _ p _ _ _ _ _ => exact p.positive
  | step _ more _ ih => exact Nat.lt_of_le_of_lt ih (Phase.smaller more)

theorem first_next (it : ObjectId) (f : V) :
    (Phase.capture it).advance f =
      .continueAt (.invoke ⟨it,f⟩ ⟨.next,.undef⟩ f) ∧
    (Phase.invoke ⟨it,f⟩ ⟨.next,.undef⟩ f).query =
      .call (.method .next) it f [.undef] :=
  ⟨rfl,rfl⟩

theorem cached_next (r : Record) (v : V) :
    (resume r ⟨.next,v⟩).query = .call (.method .next) r.iterator r.captured [v] := rfl

theorem throw_lookup (r : Record) (v : V) :
    (resume r ⟨.raise,v⟩).query = .get r.iterator .raise := rfl

theorem return_lookup (r : Record) (v : V) :
    (resume r ⟨.leave,v⟩).query = .get r.iterator .leave := rfl

theorem ignored_start (h : Memory) (x y : V) :
    Plan.make h .start ⟨.next,x⟩ = Plan.make h .start ⟨.next,y⟩ := rfl

theorem sealed (h : Memory) (v : V) :
    Plan.make h .completed ⟨.next,v⟩ = some (.bypass (.ok .undef)) ∧
    Plan.make h .completed ⟨.leave,v⟩ = some (.bypass (.ok v)) ∧
    Plan.make h .completed ⟨.raise,v⟩ = some (.bypass (.error (.user v))) :=
  ⟨rfl,rfl,rfl⟩

theorem no_start (h : Memory) (v : V) :
    Plan.make h .start ⟨.leave,v⟩ = some (.bypass (.ok v)) ∧
    Plan.make h .start ⟨.raise,v⟩ = some (.bypass (.error (.user v))) :=
  ⟨rfl,rfl⟩

theorem missing_return (r : Record) (sent f : V) (absent : nullish f = true) :
    (resume r ⟨.leave,sent⟩).advance f = .stop (.returned sent) := by
  change (Phase.select r ⟨.leave,sent⟩).advance f = _
  rw [Phase.advance,absent]; rfl

theorem missing_throw (r : Record) (sent f : V) (absent : nullish f = true) :
    (resume r ⟨.raise,sent⟩).advance f = .continueAt (.closing r.iterator) := by
  change (Phase.select r ⟨.raise,sent⟩).advance f = _
  rw [Phase.advance,absent]; rfl

theorem close_without_method (i : ObjectId) (f : V) (absent : nullish f = true) :
    (Phase.closing i).advance f = .stop (.abrupt (.typeError .missingThrow)) := by
  rw [Phase.advance,absent]; rfl

theorem close_with_method (i : ObjectId) (f : V) (present : nullish f = false) :
    (Phase.closing i).advance f = .continueAt (.cleanup i f) ∧
    (Phase.cleanup i f).query = .call .close i f [] := by
  refine ⟨?_,rfl⟩
  rw [Phase.advance,present]; rfl

theorem close_object (i j : ObjectId) (f : V) :
    (Phase.cleanup i f).advance (.object j) = .stop (.abrupt (.typeError .missingThrow)) := rfl

theorem close_primitive (i : ObjectId) (f : V) (d : Datum) :
    (Phase.cleanup i f).advance (.primitive d) = .stop (.abrupt (.typeError .close)) := rfl

theorem close_throws {host : Host S} {h t : S} {i f e}
    (called : host h (.call .close i f []) = some (.error e,t)) :
    transact host h (.cleanup i f) =
      some ⟨.abrupt e,t,[⟨.call .close i f [],.error e⟩]⟩ :=
  transact_iff.mpr (.stop called rfl)

theorem close_preserves_failure {host : Host S} {h a b t : S} {r : Record} {sent g f e}
    (tried : host h (.get r.iterator .raise) = some (.ok g,a))
    (absent : nullish g = true)
    (found : host a (.get r.iterator .leave) = some (.ok f,b))
    (present : nullish f = false)
    (called : host b (.call .close r.iterator f []) = some (.error e,t)) :
    transact host h (resume r ⟨.raise,sent⟩) =
      some ⟨.abrupt e,t,[⟨.get r.iterator .raise,.ok g⟩,
        ⟨.get r.iterator .leave,.ok f⟩,⟨.call .close r.iterator f [],.error e⟩]⟩ := by
  let last : Receipt S := ⟨.abrupt e,t,[⟨.call .close r.iterator f [],.error e⟩]⟩
  have finished : Trace host b (.cleanup r.iterator f) last :=
    transact_iff.mp (close_throws called)
  have closed := Trace.step (p := .closing r.iterator) found
    (close_with_method r.iterator f present).1 finished
  exact transact_iff.mpr (Trace.step (p := resume r ⟨.raise,sent⟩)
    tried (missing_throw r sent g absent) closed)

theorem delegated_object {host : Host S} {h t : S} {j v}
    (r : Record) (method : Method)
    (read : host h (.get j .done) = some (.ok v,t))
    (more : Objects.Properties.truthy v = false) :
    transact host h (.complete r method j) =
      some ⟨.yield r j,t,[⟨.get j .done,.ok v⟩]⟩ := by
  apply transact_iff.mpr
  refine Trace.stop read ?_
  change (Phase.complete r method j).advance v = _
  rw [Phase.advance,more]; rfl

theorem same_object (r : Record) (i j : ObjectId) (h : Memory) (events : List Event) :
    deliver i ⟨.yield r j,h,events⟩ =
      some (.ok (.object j),h.bind i (.generator (.waiting r))) := rfl

theorem finishing (r : Record) (method : Method) (j : ObjectId) (v : V)
    (done : Objects.Properties.truthy v = true) :
    (Phase.complete r method j).advance v = .continueAt (.value method j) := by
  rw [Phase.advance,done]; rfl

theorem final_value (j : ObjectId) (v : V) :
    (Phase.value .next j).advance v = .stop (.normal v) ∧
    (Phase.value .raise j).advance v = .stop (.normal v) ∧
    (Phase.value .leave j).advance v = .stop (.returned v) :=
  ⟨rfl,rfl,rfl⟩

theorem abrupt_retains_heap {host : Host S} {h t : S} {e} {p : Phase}
    (observed : host h p.query = some (.error e,t)) :
    transact host h p = some ⟨.abrupt e,t,[⟨p.query,.error e⟩]⟩ :=
  transact_iff.mpr (.stop observed rfl)

theorem return_bypasses_catch (h : Memory) (v : V) :
    h.finishBody (.returned v) = some (.ok v,h) := rfl

theorem caught_identity (h : Memory) (v : V) :
    h.materialize (.user v) = (v,h) := rfl

theorem returning_with_cleanup {h t : Memory} {v : V} (i : ObjectId) (events : List Event)
    (cleaned : effects {} h h.generator.cleanup = some t) :
    deliver i ⟨.returned v,h,events⟩ = some (t.settle i (.ok v)) := by
  change (do let s ← effects {} h h.generator.cleanup; return s.settle i (.ok v)) = _
  exact repack cleaned rfl

theorem initialized_done (v : V) (b : Bool) :
    (resultObject v b).own Field.done.key = some (.fresh (.primitive (.flag b))) :=
  Object.own_put ..

theorem initialized_value (v : V) (b : Bool) :
    (resultObject v b).own Field.value.key = some (.fresh v) := by
  rw [resultObject,Object.own_put_other _ (show Field.value.key ≠ Field.done.key by decide)]
  exact Object.own_put ..
end JsProof.Test262.YieldDelegate
