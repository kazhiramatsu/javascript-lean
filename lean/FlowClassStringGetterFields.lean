import FlowClassStringGetterDispatch

/-! Allocate a fresh getter identity for each accessor and register its
    body without running it. Field installation checks the current
    object and defines a new enumerable, configurable property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGetter.GetterFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code OutcomeCode V allocate)
open Values (Datum)

abbrev Script := Flow.Linear.Code Realm

def world : Flow.Linear.Cell Realm World where
  get r := r.heap
  put r t := ⟨t,r.table⟩
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def build : Field → Script Descriptor
  | .data member => world.embed (StringScripts.StringFlow.member member)
  | .getter g => (world.embed (allocate {})).bind fun j => .read fun r =>
    .write {r with table := (j,g) :: r.table} (.done (.accessor (some j) none true true))

theorem build_effect (r f) : effect (build f) r = make r f := by
  cases f with
  | getter => rfl
  | data member =>
    rw [build,world.embedded,StringScripts.StringFlow.member_effect,make]
    dsimp only [world]
    cases StringScripts.field member r.heap <;> rfl

def defineAt (i : ObjectId) (entry : Key × Field) : Script Unit :=
  (build entry.2).bind fun d => .read fun t => fetch (t.heap.node i) fun o =>
    insist (o.extensible && (o.own entry.1).isNone) <|
      .write {t with heap := t.heap.setNode i (o.put entry.1 d)} (.done ())

theorem define_effect (i r k f) :
    effect (defineAt i (k,f)) r = (install i r k f).map Flow.Linear.Commands.receipt := by
  rw [defineAt,sequence,build_effect,install]
  dsimp only
  cases make r f with
  | none => rfl
  | some pair =>
    rcases pair with ⟨d,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
    cases t.heap.node i with
    | none => rfl
    | some o =>
      dsimp only [fetch,Option.bind_some]
      cases o.extensible && (o.own k).isNone <;> rfl

theorem define_iff {i r k f u} :
    Runs machine (defineAt i (k,f)) r () u ↔ Installed i r k f u := by
  rw [Flow.Linear.Commands.exact_run (define_effect i r k f)]
  refine ⟨installed,?_⟩
  rintro ⟨d,t,o,made,found,ext,absent,rfl,_⟩
  rw [install,made]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [found]
  dsimp only [Option.bind_some]
  rw [ext,absent]
  rfl

theorem fields_iff {i r fs u} :
    Runs machine (Flow.Series.compile (defineAt i) fs) r () u ↔ Defined i r fs u := by
  induction fs generalizing r with
  | nil =>
    constructor
    · intro ran; cases ran; exact .empty
    intro ok; cases ok; exact .done
  | cons entry fs ih =>
    rcases entry with ⟨k,f⟩
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨t,head,tail⟩
      exact .next (define_iff.mp head) (ih.mp tail)
    intro ok
    cases ok with
    | next step rest => exact ⟨_,define_iff.mpr step,ih.mpr rest⟩

end JsProof.Test262.StringGetter.GetterFlow
