import FlowClassRegExpSplitAllocate

/-! Load each declaration in the current frame. Saving the name and code
    for the splitter is separate from assigning the mutable binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

abbrev ScriptCode := Flow.Linear.Code Frame

def frame : Flow.Linear.Cell Frame World where
  get := Frame.heap
  put x h := {x with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def startValue (name : String) : Initializer → ScriptCode V
  | .value d => .done (.primitive d)
  | .receiver => (frame.embed newReceiver).bind fun i => .done (.object i)
  | .record fs => (frame.embed (record fs)).bind fun i => .done (.object i)
  | .machine b => (frame.embed (build b)).bind fun i =>
    .read fun x => .write ⟨x.heap,some (name,i,b)⟩ (.done (.object i))

theorem start_effect (n a x) : effect (startValue n a) x = initValue x n a := by
  cases a with
  | value | receiver => rfl
  | record fs =>
    rw [startValue,sequence,frame.embedded,record_effect,initValue]
    dsimp only [frame]
    cases RegExpResult.literal field (RegExpResult.start x.heap) fs <;> rfl
  | machine b =>
    rw [startValue,sequence,frame.embedded,build_effect,initValue]
    dsimp only [frame]
    cases make b x.heap <;> rfl

theorem start_iff {n a x v y} :
    Runs machine (startValue n a) x v y ↔ Initialized x n a v y := by
  constructor
  · rw [Flow.Linear.runs_iff,start_effect]
    exact initialized
  intro init
  cases init with
  | value => exact .done
  | receiver hit =>
    rw [Flow.Linear.runs_iff,start_effect,initValue,hit]
  | record lit =>
    have get := Flow.Linear.runs_iff.mp (record_iff.mpr ⟨_,lit,rfl⟩)
    rw [Flow.Linear.runs_iff,startValue,sequence,frame.embedded]
    dsimp only [frame]
    rw [get]
    rfl
  | machine made =>
    have get := Flow.Linear.runs_iff.mp (build_iff.mpr made)
    rw [Flow.Linear.runs_iff,startValue,sequence,frame.embedded]
    dsimp only [frame]
    rw [get]
    rfl

def declarations : List Decl → ScriptCode Unit
  | [] => .done ()
  | (name,e) :: rest => (startValue name e).bind fun v =>
    .read fun x => .write (x.bind name v) (declarations rest)

theorem load_iff {decls x y} :
    Runs machine (declarations decls) x () y ↔ Loaded x decls y := by
  induction decls generalizing x with
  | nil => constructor <;> intro ok <;> cases ok <;> constructor
  | cons d rest ih =>
    obtain ⟨n,e⟩ := d
    rw [declarations,Runs.bind_iff]
    constructor
    · rintro ⟨v,w,start,left⟩
      rw [Runs.read_iff,Runs.write_iff] at left
      exact .cons (start_iff.mp start) (read_back ..) (ih.mp left)
    intro result
    cases result with
    | cons init _ tail => exact ⟨_,_,start_iff.mpr init,.read (.write (ih.mpr tail))⟩

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
