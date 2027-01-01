import FlowClassArgRead

/-! Create the unmapped object before resolving any initializer. In
    this language the initializers can read actuals but cannot read or
    mutate local names. Their resulting values are then installed in order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults.DefaultMapFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine)
open Flow.Linear.Query (Reads)
open ArgumentScripts.MapFlow (Focus Code Move frame focus chain step step_iff)

open ArgumentScripts.MapFlow (make made prepare prepare_effect params params_effect pair unpack)
open DescriptorScripts (fresh bindName)

def empty (p : Program) : Program := {p with params := []}

def start (p : Program) (i : ObjectId) : Code Focus :=
  .read fun h => .write (bindName h p.counter (number 0))
    (prepare true ⟨[],[],[]⟩ [] i)

theorem start_effect (p i h) :
    effect (start p i) h = some (pair ((empty p).setup h i)) := by
  rw [start,effect,effect,prepare_effect]
  rfl

def setup (p : Program) (i : ObjectId) : Code Focus :=
  (start p i).bind fun r =>
  (resolveAll r.1 p.params p.values).bind fun bound =>
  (params p.names bound).bind fun _ => .done r

theorem setup_effect {p : Program} {i h}
    (safe : p.safe = true)
    (object : DescriptorScripts.actuals fresh p.values = some (.normal (.object i),h)) :
    effect (setup p i) h = some (pair (p.setup h i)) := by
  have entry : Entered (empty p) ((empty p).setup h i) :=
    ⟨initialized ..,i,h,object,rfl⟩
  rw [setup,sequence,start_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some,pair,focus]
  rw [sequence,resolved entry _ _ safe]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,params_effect]
  rfl

def prelude (p : Program) : Code Focus :=
  (Flow.Events.compile (fun x : Lit => .done (constant x)) p.actuals).bind fun vs =>
  (make vs).bind (setup p)

theorem inputs (vs : List Lit) (h : Store) :
    effect (Flow.Events.compile (fun x : Lit => (Flow.Plan.done (constant x) : Code Val)) vs) h =
      some (vs.map constant,h) := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    rw [Flow.Events.compile,sequence,effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih]; rfl

theorem prelude_iff {p : Program} (safe : p.safe = true) {m} :
    Move (prelude p) fresh m ↔ Entered p m := by
  rw [Move,prelude,Flow.Linear.runs_iff,sequence,inputs]
  change effect ((make p.values).bind (setup p)) fresh = some _ ↔ _
  rw [← Flow.Linear.runs_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨i,h,madeObject,installed⟩
    have object := made.mp madeObject
    exact ⟨initialized ..,i,h,object,(unpack (setup_effect safe object)).mp installed⟩
  · rintro ⟨_,i,h,object,rfl⟩
    exact ⟨i,h,made.mpr object,(unpack (setup_effect safe object)).mpr rfl⟩

end JsProof.Test262.ArgumentDefaults.DefaultMapFlow
