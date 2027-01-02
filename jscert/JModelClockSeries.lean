import JModelClockAction
import JModelIndexedSeries

/-!
A stream is indexed by the row number, so later clock reads never
restart at zero. Every completed row allocates exactly one fresh date
and preserves all earlier dates through the final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ClockRead
open Test262 Test262.DateGetter
open Objects Objects.Dates
open DateRealm (Live Holds Created Resolved)
open GeneratorMeta (V key ascii unpack repack)
open Flow (Plan Runs System)
variable {S : Type} {r : DateRealm.Realm} {m base : Method} {i : ObjectId}
  {w t u : World S} {e out : Epoch} {clock : Clock} {env : DateExpr.Env}
  {k : Nat} {now : Int} {q : DateGetter.Row} {xs ys rows : List DateGetter.Row}

def series (env : DateExpr.Env) (clock : Clock) (r : DateRealm.Realm) (k : Nat)
    (rows : List DateGetter.Row) : Code S Unit :=
  IndexedSeries.compile (fun j => action env (clock.millis j) r) k rows

theorem series_iff (pre : Live r base w) :
    Runs (machine r) (series env clock r k rows) w () t ↔ DateGetter.Calls env clock r k w rows t := by
  induction rows generalizing k w with
  | nil =>
    rw [series,IndexedSeries.nil]
    exact ⟨fun eq => by cases eq; exact .nil,fun ran => by cases ran; rfl⟩
  | cons q qs ih =>
    rw [series,IndexedSeries.cons]
    constructor
    · rintro ⟨b,one,rest⟩
      have call := (action_iff pre).mp one
      exact .cons call ((ih (pre.preserved (footprint call).1)).mp rest)
    · intro ran
      cases ran with
      | cons call rest =>
        exact ⟨_,(action_iff pre).mpr call,(ih (pre.preserved (footprint call).1)).mpr rest⟩

theorem extent (ran : DateGetter.Calls env clock r k w rows t) :
    w.extendsHeap t ∧ t.heap.nodes.length = w.heap.nodes.length + rows.length := by
  induction ran with
  | nil => exact ⟨World.refl _,rfl⟩
  | @cons k a q b qs t call rest ih =>
    obtain ⟨ext,len,_⟩ := footprint call
    exact ⟨World.append ext ih.1,by rw [ih.2,len,List.length_cons,Nat.succ_add,Nat.add_succ]⟩

theorem keep {w t : World S} (has : Holds r w i e) (ext : w.extendsHeap t) :
    Holds r t i e := by
  obtain ⟨node,slot⟩ := ext.2 i _ has.node
  exact ⟨node,slot.trans has.slot,has.valid⟩

theorem at_row (pre : Live r base w)
    (run : Runs (machine r) (series env clock r k (xs ++ q::ys)) w () t) :
    ∃ a b x e out,
      DateGetter.Calls env clock r k w xs a ∧
      Arguments env (clock.millis (k+xs.length)) q.arg x ∧ Construct x e ∧
      Created r a e (w.heap.nodes.length+xs.length) b ∧
      Resolved r q.method b (w.heap.nodes.length+xs.length) ∧
      ReadUTC q.method e out ∧ Matches out q.expected ∧
      DateGetter.Calls env clock r (k+xs.length+1) b ys t ∧
      Holds r t (w.heap.nodes.length+xs.length) e := by
  obtain ⟨a,b,head,one,more⟩ := IndexedSeries.focus.mp run
  have first := (series_iff pre).mp head
  obtain ⟨ext,len⟩ := extent first
  have previous := pre.preserved ext
  have call := (action_iff previous).mp one
  have last := (series_iff (previous.preserved (footprint call).1)).mp more
  obtain ⟨x,e,i,out,arg,build,made,got,_,read,ok⟩ := call
  cases (identity made).trans len
  exact ⟨a,b,x,e,out,first,arg,build,made,got,read,ok,last,keep made.holds (extent last).1⟩

end JsProof.JSCert.Registered.ClockRead
