import Test262IteratorProposalSequence
import ObjectIteratorProposalYield

/-! Demand from a generator through the proposal helper. The suspended
cursor and array identities belong to the active sequence. Failure of
a modelling precondition poisons the final result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProposalSequence
open Objects
open GeneratorMeta (key V guarded)
open IteratorTrace (root arrayProto helperProto)
open IteratorPlan (staticRead static_get)
open IteratorProposal (Method)
open IteratorProposalValidation (request)
open IteratorProposalFirst (isLazy)
open Iteration.Proposal (Cursor Plan beginAt Started start start_iff validate)
open Iteration.Proposal.Group (Machine resume Resumed resumed Presents resumed_array)

structure Frame where
  source : ObjectId
  helper : ObjectId
  record : Iteration.Record

def install (i : ObjectId) (plan : Plan) (h : Memory) (r : Iteration.Record) : Frame × Memory :=
  let (j,t) := h.allocate {prototype := some helperProto}
  (⟨i,j,r⟩,save t {(data t) with saved := some (beginAt plan)})

def launch (h : Memory) (ns : List Nat) (m : Method) (size opt : V) : Option (Frame × Memory) := do
  let (i,t) ← generate h ns
  guard (decide (staticRead t i (key m.name) = some (.object m.id)))
  let q := request m size opt
  let .accept plan := validate q | none
  guard (isLazy plan)
  let (.normal (_,r),u) ← start (context i) t q (.object i) | none
  return install i plan u r

def Launched (h : Memory) (ns : List Nat) (m : Method) (size opt : V) (f : Frame) (s : Memory) :=
  ∃ i t plan l r u, Generated h ns i t ∧
    Read t i (key m.name) (.object m.id) ∧
    validate (request m size opt) = .accept plan ∧ isLazy plan = true ∧
    Started (context i) t (request m size opt) (.object i) (.normal (l,r),u) ∧
    u.node f.helper = none ∧ s.node f.helper = some {prototype := some helperProto} ∧
    install i plan u r = (f,s)

theorem launched {h ns m size opt f s} (ok : launch h ns m size opt = some (f,s)) :
    Launched h ns m size opt f s := by
  unfold launch at ok
  obtain ⟨⟨i,t⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,got,ok⟩ := Assign.bind_some_iff.mp ok
  cases val : validate (request m size opt) with
  | reject _ => dsimp only at ok; rw [val] at ok; cases ok
  | accept plan =>
    dsimp only at ok
    rw [val] at ok
    obtain ⟨_,later,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨answer,u⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
    cases answer with
    | normal pair =>
      obtain ⟨l,r⟩ := pair
      cases ok
      exact ⟨i,t,plan,l,r,u,generated made,static_get (of_decide_eq_true (guarded got)),val,
        guarded later,start_iff.mp ran,u.allocate_fresh {prototype := some helperProto},
        u.node_allocate _,rfl⟩
    | _ => cases ok

def Frame.machine (f : Frame) : Machine State :=
  ⟨hooks f.source,f.record,arrayProto,root⟩

def register (out : Iteration.Proposal.Group.Output State) : Answer :=
  let (cursor,v,h) := out
  let s := {(data h) with saved := cursor}
  match h.extra.phase with
  | .suspendedYield none =>
    match v with
    | .normal (.object j) =>
      match staticRead h j IteratorResult.valueKey with
      | some (.object i) => (v,save h {s with arrays := i::s.arrays})
      | _ => invalid h
    | _ => invalid h
  | _ => (v,save h s)

def send (f : Frame) (h : Memory) (op : Iteration.Helper.Request) : Answer :=
  match resume f.machine 24 h (data h).saved op with
  | none => invalid h
  | some out => register out

theorem sent {f : Frame} {h op}
    (ok : (data (send f h op).2).invalid = false) :
    ∃ out, Resumed f.machine h (data h).saved op out ∧
      (op = .next → Presents f.machine out) ∧ send f h op = register out := by
  unfold send at ok ⊢
  cases ran : resume f.machine 24 h (data h).saved op with
  | none => rw [ran] at ok; cases ok
  | some out =>
    refine ⟨out,resumed ran,?_,rfl⟩
    intro eq
    cases eq
    exact resumed_array (resumed ran)

end JsProof.Test262.IteratorProposalSequence
