import FlowClassSlotWrite
import FlowDeleteAliases
import FlowClassThread

/-! Thread object identity and live mappings through every descriptor
    operation. Refresh reads the surviving ordinary properties in order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentScripts.MapFlow
open Objects DescriptorScripts
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow (Runs)

abbrev Focus := ObjectId × List Link

def focus (m : Frame) : Focus := (m.id,m.links)
def frame (r : Focus) (h : Store) : Frame := ⟨h,r.1,r.2⟩

def Move (x : Code Focus) (h : Store) (t : Frame) :=
  Runs machine x h (focus t) t.heap

theorem chain {x : Code Focus} {k : Focus → Code Focus} {h t} :
    Move (x.bind k) h t ↔ ∃ m, Move x h m ∧ Move (k (focus m)) m.heap t := by
  rw [Move,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,u,a,b⟩
    exact ⟨frame r u,a,b⟩
  · rintro ⟨m,a,b⟩
    exact ⟨_,_,a,b⟩

def refresh (o : Object) (ls : List Link) : Code (List Link) :=
  Flow.RequestFree.embed (DeleteComposition.Arguments.refresh o ls)

theorem refresh_iff {o ls h rest t} :
    Runs machine (refresh o ls) h rest t ↔ Refreshed o h ls t rest :=
  Flow.RequestFree.runs_iff.trans DeleteComposition.Arguments.refresh_iff

def step (strict helper : Bool) (r : Focus) (s : Statement) : Code Focus :=
  (statement strict helper s).bind fun _ =>
  (push r.1 r.2 s).bind fun _ =>
  .read fun b => fetch (b.node r.1) fun o =>
  (refresh o r.2).bind fun next => .done (r.1,next)

theorem step_iff {strict helper s m n} :
    Move (step strict helper (focus m) s) m.heap n ↔ Transition strict helper m s n := by
  rw [Move,step,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,a,stmt,middle⟩
    obtain ⟨⟨⟩,b,write,pull⟩ := Flow.Runs.bind_iff.mp middle
    obtain ⟨o,node,refreshing⟩ := Flow.Linear.fetching.mp (Flow.Runs.read_iff.mp pull)
    obtain ⟨links,t,synced,done⟩ := Flow.Runs.bind_iff.mp refreshing
    obtain ⟨eq,state⟩ := Flow.Runs.done_iff.mp done
    cases n with
    | mk heap id mapped =>
      cases eq
      cases state
      exact ⟨_,_,_,statement_iff.mp stmt,(Flow.Linear.Commands.exact_run
        (push_effect ..)).mp write,node,refresh_iff.mp synced,rfl⟩
  · rintro ⟨a,b,o,stmt,write,node,synced,id⟩
    refine ⟨(),a,statement_iff.mpr stmt,Flow.Runs.bind_iff.mpr
      ⟨(),b,(Flow.Linear.Commands.exact_run (push_effect ..)).mpr write,.read ?_⟩⟩
    refine Flow.Linear.fetching.mpr ⟨o,node,Flow.Runs.bind_iff.mpr
      ⟨_,_,refresh_iff.mpr synced,?_⟩⟩
    apply Flow.Runs.done_iff.mpr
    simp only [focus,id,and_self]

end JsProof.Test262.ArgumentScripts.MapFlow
