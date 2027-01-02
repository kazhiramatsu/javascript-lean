import FlowClassRegExpSplitNext

/-! Run a sequence of stateful splitter probes. The induction retains
    the accepted cursor, first thrown value and final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SplitSchedule
open Objects
open Values (Text Number)
open ObjectEffect (Code next)
open Effect (Implements)
open PatternProtocol (Models Methods)
open ReplacementSchedule (proceed get get_iff write write_iff number number_iff)
open RegExpSplit (Request Cursor)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : RegExpExec.Ops S}
variable {set : Dispatcher S Q R}

open RegExpSplit (Step classify)

def loop (m : Methods S Q R) (set : Dispatcher S Q R) (ops : RegExpExec.Ops S)
    (q : Request) : Nat → Cursor → Code S Q R Objects.Value
  | 0,_ => .blocked "regular expression split budget"
  | n+1,x => (advance m set ops q x).bind fun answer => .read fun h =>
    match classify q.array x (answer,h) with
    | (.exit code,_) => .done code
    | (.again,y) => loop m set ops q n y.1

theorem unchanged (q : Request) (x : Cursor) (answer : RegExpSplit.Reply S) :
    (classify q.array x answer).2.2 = answer.2 := by
  rcases answer with ⟨(_|_|_),h⟩ <;> try rfl
  rename_i hit
  cases hit <;> rfl

theorem loop_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter)
    {h q fuel x code t} :
    Runs sys (loop m set ops q fuel x) h code t ↔
      ∃ y, PostTest.Within (Step ops q) fuel (x,h) code y ∧ y.2 = t := by
  induction fuel generalizing h x with
  | zero =>
    exact ⟨fun no => (by cases no),fun ⟨_,no,_⟩ => by cases no⟩
  | succ n ih =>
    rw [loop,Runs.bind_iff]
    constructor
    · rintro ⟨answer,u,head,tail⟩
      have got := (advance_iff ok store).mp head
      rw [Runs.read_iff] at tail
      have same := unchanged q x (answer,u)
      cases result : classify q.array x (answer,u) with
      | mk a y =>
        rw [result] at same tail
        change y.2 = u at same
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
      refine ⟨answer,u,(advance_iff ok store).mpr got,Runs.read_iff.mpr ?_⟩
      have same := unchanged q x (answer,u)
      rw [result] at same ⊢
      exact Runs.done_iff.mpr ⟨rfl,same.symm⟩
    | @next _ y _ _ _ first rest =>
      obtain ⟨⟨answer,u⟩,got,result⟩ := first
      refine ⟨answer,u,(advance_iff ok store).mpr got,Runs.read_iff.mpr ?_⟩
      have same := unchanged q x (answer,u)
      rw [result] at same ⊢
      change y.2 = u at same
      rw [← same]
      exact ih.mpr ⟨_,rest,rfl⟩

theorem scan_iff (ok : Models sys m ops) (store : Dispatches sys set ops.setter) (q fuel) :
    Implements sys (loop m set ops q fuel ⟨0,0,0⟩) (RegExpSplit.scan ops q fuel) := by
  intro h code t
  rw [loop_iff ok store,RegExpSplit.scan_iff,RegExpSplit.Scanned]
  refine ⟨fun ⟨y,steps,eq⟩ => ⟨_,y,steps,Prod.ext rfl eq⟩,?_⟩
  rintro ⟨_,y,steps,eq⟩
  cases eq
  exact ⟨y,steps,rfl⟩

theorem complete (ok : Models sys m ops) (store : Dispatches sys set ops.setter)
    {q x h code t} :
    (∃ fuel, Runs sys (loop m set ops q fuel x) h code t) ↔
      ∃ y, PostTest.Ran (Step ops q) (x,h) code y ∧ y.2 = t := by
  constructor
  · rintro ⟨n,ran⟩
    obtain ⟨y,within,eq⟩ := (loop_iff ok store).mp ran
    exact ⟨y,PostTest.erase within,eq⟩
  rintro ⟨y,ran,eq⟩
  obtain ⟨n,all⟩ := PostTest.finite ran
  exact ⟨n,(loop_iff ok store).mpr ⟨y,all n (Nat.le_refl _),eq⟩⟩

end JsProof.Flow.SplitSchedule
