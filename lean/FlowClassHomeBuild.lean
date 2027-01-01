import FlowClassHomeCall
import FlowClassOrderFrame
import FlowSeries

/-! Build both objects and capture the home identity at each definition,
    before changing its prototype. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedHome.HomeFlow
open Values (Text Number Datum)
open Objects (ObjectId Key Object)
open Flow (Runs)
open Flow.Linear (machine expansion effect runs_iff effect_of_implements)
open Flow.Effect (Implements)
open ComputedAccess (fold Steps)

variable {h t : Store}
open Flow.OrdinaryAccess (allocated edit edited edit_iff)
open ComputedOrder.OrderFlow (unpack repack)

def closure (code : Code) : Command ObjectId :=
  .read fun h =>
    let (id,next) := allocate h code
    .write next (.done id)

theorem closed {A} {code} {k : ObjectId → Command A} {a} :
    Runs machine ((closure code).bind k) h a t ↔
      Runs machine (k (allocate h code).1) (allocate h code).2 a t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    rw [closure,Runs.read_iff,Runs.write_iff,Runs.done_iff] at first
    obtain ⟨rfl,rfl⟩ := first
    exact last
  · exact fun last => ⟨_,_,.read (.write (.done ..)),last⟩

def fields (id : ObjectId) : Form → Objects.Properties.Fields
  | .getter => ComputedAccess.accessor false true id
  | .setter => ComputedAccess.accessor true true id
  | .method => .full (.fresh (.object id))

def member (home : ObjectId) (e : Entry) : Command Unit :=
  Flow.Linear.fetch (e.name.evaluate ⟨true,false⟩) fun key =>
  (closure (.entry home e.form e.first)).bind fun id =>
  edit (fun h => put h home key (fields id e.form)) ()

theorem member_iff {home e} : Runs machine (member home e) h () t ↔
    install home h e = some t := by
  unfold member install
  cases e.name.evaluate ⟨true,false⟩ with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some key =>
    rw [Flow.Linear.fetch,closed,edit_iff]
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases e.form <;> constructor
    all_goals
      first
      | intro built; obtain ⟨_,written,eq⟩ := unpack built; cases eq; exact written
      | intro written; exact repack written rfl

theorem series_iff {X} {step : X → Command Unit} {run : Store → X → Option Store}
    (ok : ∀ {s x u}, Runs machine (step x) s () u ↔ run s x = some u) {xs} :
    Runs machine (Flow.Series.compile step xs) h () t ↔ fold run h xs = some t := by
  induction xs generalizing h with
  | nil => rw [Flow.Series.empty,fold,Option.some.injEq]
  | cons x xs ih =>
    rw [Flow.Series.cons,fold]
    constructor
    · rintro ⟨_,one,tail⟩
      exact repack (ok.mp one) (ih.mp tail)
    · intro built
      obtain ⟨_,one,tail⟩ := unpack built
      exact ⟨_,ok.mpr one,ih.mpr tail⟩

def create (p : Program) : Command (ObjectId × ObjectId) :=
  (Flow.OrdinaryAccess.fresh fresh).bind fun proto =>
  (closure (.parent p.parent)).bind fun id =>
  (edit (fun h => put h proto methodKey (.full (.fresh (.object id)))) ()).bind fun _ =>
  (Flow.OrdinaryAccess.fresh fresh).bind fun home =>
  (Flow.Series.compile (member home) p.entries).bind fun _ => .done (home,proto)

theorem create_iff {p home proto} :
    Runs machine (create p) initial (home,proto) t ↔ objects p = some (home,proto,t) := by
  rw [create,allocated,closed,edited]
  unfold objects
  constructor
  · rintro ⟨_,installed,body⟩
    rw [allocated,Runs.bind_iff] at body
    obtain ⟨⟨⟩,_,members,last⟩ := body
    cases last
    exact repack installed (repack ((series_iff member_iff).mp members) rfl)
  · intro built
    obtain ⟨_,installed,more⟩ := unpack built
    obtain ⟨_,members,last⟩ := unpack more
    cases last
    exact ⟨_,installed,allocated.mpr (Runs.bind_iff.mpr
      ⟨(),_,(series_iff member_iff).mpr members,.done ..⟩)⟩

end JsProof.Test262.ComputedHome.HomeFlow
