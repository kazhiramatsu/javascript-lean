import FlowClassRegExpMatchAppend

/-! Carry the current result count with each completed iteration. Distinguish a null first result, a completed nonempty result and an abrupt or unsupported continuation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.MatchSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open ReplacementSchedule (proceed get get_iff write write_iff)
open ReplacementSchedule (advance advance_iff)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}
open RegExpExec (Request)
open OrdinaryAccess (Dispatcher Dispatches)
variable {set : Dispatcher S Q R}

open RegExpMatches (Cursor Step classify)

def collectResults (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) (array : ObjectId) : Nat → Nat → Code S Q R Objects.Value
  | 0,_ => .blocked "regular expression match budget"
  | n+1,count => (request m set ops q array count).bind fun answer => .read fun h =>
    match classify array count (answer,h) with
    | (.exit code,_) => .done code
    | (.again,y) => collectResults m set ops q array n y.count

theorem unchanged (array count) (answer : RegExpMatches.Answer S) :
    (classify array count answer).2.heap = answer.2 := by
  rcases answer with ⟨(_|_|_),h⟩ <;> try rfl
  rename_i hit
  cases hit <;> rfl

theorem results_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter)
    {h q array fuel count code t} :
    Runs sys (collectResults m set ops q array fuel count) h code t ↔
      ∃ y, PostTest.Within (Step ops q array) fuel ⟨h,count⟩ code y ∧ y.heap = t := by
  induction fuel generalizing h count with
  | zero =>
    exact ⟨fun no => (by cases no),fun ⟨_,no,_⟩ => by cases no⟩
  | succ n ih =>
    rw [collectResults,Runs.bind_iff]
    constructor
    · rintro ⟨answer,u,head,tail⟩
      have got := (requested ok store).mp head
      rw [Runs.read_iff] at tail
      have same := unchanged array count (answer,u)
      cases result : classify array count (answer,u) with
      | mk a y =>
        rw [result] at same tail
        change y.heap = u at same
        cases a with
        | exit c =>
          cases tail
          exact ⟨y,.stop ⟨(answer,_),got,result⟩,same⟩
        | again =>
          obtain ⟨z,endRun,eq⟩ := ih.mp tail
          rw [← same] at endRun
          exact ⟨z,.next ⟨(answer,_),got,result⟩ endRun,eq⟩
    rintro ⟨z,steps,rfl⟩
    cases steps with
    | stop last =>
      obtain ⟨⟨answer,u⟩,got,result⟩ := last
      refine ⟨answer,u,(requested ok store).mpr got,Runs.read_iff.mpr ?_⟩
      have same := unchanged array count (answer,u)
      rw [result] at same ⊢
      exact Runs.done_iff.mpr ⟨rfl,same.symm⟩
    | @next _ y _ _ _ first rest =>
      obtain ⟨⟨answer,u⟩,got,result⟩ := first
      refine ⟨answer,u,(requested ok store).mpr got,Runs.read_iff.mpr ?_⟩
      have same := unchanged array count (answer,u)
      rw [result] at same ⊢
      change y.heap = u at same
      rw [← same]
      exact ih.mpr ⟨_,rest,rfl⟩

def collect (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) (proto fuel : Nat) : Code S Q R Objects.Value := .read fun h =>
  let (array,t) := RegExpMatches.allocate proto h
  .write t (collectResults m set ops q array fuel 0)

theorem collect_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter) (q proto fuel) :
    Implements sys (collect m set ops q proto fuel) (RegExpMatches.collect ops q proto fuel) := by
  intro h out t
  rw [collect,Runs.read_iff,RegExpMatches.collect_iff,RegExpMatches.Collected]
  cases RegExpMatches.allocate proto h
  dsimp only
  rw [Runs.write_iff,results_iff ok store]
  refine ⟨fun ⟨y,steps,eq⟩ => ⟨_,y,steps,Prod.ext rfl eq⟩,?_⟩
  rintro ⟨_,y,steps,eq⟩
  cases eq
  exact ⟨y,steps,rfl⟩

end JsProof.Flow.MatchSchedule
