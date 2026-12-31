import Test262TemporalMonthLoopRead

/-!
Bind the month-code theorem to the getter on a live prototype. The search uses the decoded calendar fields of the actual receiver, including its brand and internal payload.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthLoop
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Host Start)
open TemporalDay (Extension)
open TemporalMove (Context State make)
open TemporalLex (take)
open GeneratorMeta (V key)
open TopLevel (Env)
open CountedLoop (checks Increment value)
open TemporalChain (Global Write)
variable {S : Type} {r : Host} {p : Program} {fn i : ObjectId} {v : DateValue}
  {w t z : World S} {a b d : Calendars} {e f g : Env} {strict : Bool} {y m : Nat}

structure Live (r : Host) (fn : ObjectId) (p : Program) (w : World S) : Prop where
  ready : TemporalBoundary.Live r p.params w
  code : TemporalEnd.Field r.parent p.params w "monthCode" fn

theorem Live.keep (h : Live r fn p w) (ext : w.extendsHeap t) : Live r fn p t :=
  ⟨h.ready.keep ext,⟨TemporalBrand.keeps ext h.code.1,h.code.2⟩⟩

open TemporalLunarDelta.Sample (realm world prototype)

theorem possible (p : Program) : Live realm.prior 25 p (world p.params) :=
  ⟨(TemporalLunarDelta.Sample.live p.params).methods.before,
    ⟨⟨prototype,rfl,Object.own_put _ _ _⟩,rfl⟩⟩

def text (p : Program) (v : DateValue) := Options.ascii (v.read .iso p.kind).monthCode
def result (p : Program) (v : DateValue) : V := .primitive (.text (text p v))

structure Observed (r : Host) (fn : ObjectId) (p : Program) (w : World S)
    (a : Calendars) (i : ObjectId) (v : DateValue) : Prop where
  slot : At r.host p.params v w a i
  read : ∀ call : Calls S, call fn (.object i) [] w.heap = (.normal (result p v),w.heap) →
    Get call w.heap i (key "monthCode") (.object i) 2 (.normal (result p v),w.heap)
  brand : enter w.slots (.require p.kind.family) (.object i) [] w.heap
    (fun _ _ h => some (.normal (result p v),h)) = some (.normal (result p v),w.heap)
  decode : Civil.decode .iso p.kind v.place.year (v.payload p.kind) = some (v.read .iso p.kind)
  suffix : Strings.Search.position .endsWith (text p v) (Options.ascii "L") .undef =
    .done (.flag false)

theorem observed (home : Live r fn p w) (slot : At r.host p.params v w a i)
    (good : Shift.Valid .iso p.kind v) : Observed r fn p w a i v := by
  refine ⟨slot,?_,accepted slot.brand _ _ _,good.read.1,MonthLoop.noLeap good⟩
  intro call eq
  obtain ⟨o,node,own⟩ := home.code.1
  refine ⟨_,Search.parent slot.node rfl rfl (.own node own),?_⟩
  rw [← eq]
  exact Objects.Read.getter

end JsProof.Test262.TemporalMonthLoop
