import FlowClassRegExpRequest

/-! The replacement scan stores only identities. Its accumulator is reversed at the exit, and the heap at that exit is the state in which captures will be read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ReplacementSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open RegExpReplace (Capture Captures Material)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}
open RegExpExec (Request)
open OrdinaryAccess (Dispatcher Dispatches)
variable {set : Dispatcher S Q R}

open RegExpReplace (Cursor Results Step classify)

def collectResults (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) : Nat → Results → Code S Q R Results
  | 0,_ => .blocked "regular expression scan budget"
  | n+1,rev => (request m set ops q .active).bind fun answer => .read fun h =>
    match classify q rev (answer,h) with
    | (.exit code,_) => .done code
    | (.again,y) => collectResults m set ops q n y.rev

theorem unchanged (q rev) (answer : RegExpReplace.Answer S) :
    (classify q rev answer).2.heap = answer.2 := by
  rcases answer with ⟨(_|_|_),h⟩ <;> try rfl
  rename_i hit
  cases hit <;> rfl

theorem results_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter)
    {h q fuel rev code t} :
    Runs sys (collectResults m set ops q fuel rev) h code t ↔
      ∃ y, PostTest.Within (Step ops q) fuel ⟨h,rev⟩ code y ∧ y.heap = t := by
  induction fuel generalizing h rev with
  | zero =>
    exact ⟨fun no => (by cases no),fun ⟨_,no,_⟩ => by cases no⟩
  | succ n ih =>
    rw [collectResults,Runs.bind_iff]
    constructor
    · rintro ⟨answer,u,head,tail⟩
      have got := (requested ok store).mp head
      rw [Runs.read_iff] at tail
      have same := unchanged q rev (answer,u)
      cases result : classify q rev (answer,u) with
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
      have same := unchanged q rev (answer,u)
      rw [result] at same ⊢
      exact Runs.done_iff.mpr ⟨rfl,same.symm⟩
    | @next _ y _ _ _ first rest =>
      obtain ⟨⟨answer,u⟩,got,result⟩ := first
      refine ⟨answer,u,(requested ok store).mpr got,Runs.read_iff.mpr ?_⟩
      have same := unchanged q rev (answer,u)
      rw [result] at same ⊢
      change y.heap = u at same
      rw [← same]
      exact ih.mpr ⟨_,rest,rfl⟩

end JsProof.Flow.ReplacementSchedule
