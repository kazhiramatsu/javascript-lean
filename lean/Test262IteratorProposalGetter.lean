import Test262IteratorProposalDirectProofs

/-! An ordinary object literal with a next accessor. Evaluating the
getter initializes its private lexical state and allocates a *fresh*
function. Iteration thereafter calls that identity directly. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalGetter
open Objects
open IteratorTrace (Cell Memory Response root stuck)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (nextKey)

def getter := IteratorProposalDirect.initial.nodes.length
def receiver := getter+1
def callback := receiver+1
def helper := callback+1

def source (proto : ObjectId) : Object :=
  {prototype := some proto,properties := [(nextKey,.accessor (some getter) none true true)]}

def literal (proto : ObjectId := root) : Memory :=
  let h := IteratorProposalDirect.initial
  {h with nodes := h.nodes ++ [ordinaryFunction,source proto]}

def obtainFn (init : Memory → Memory) (h : Memory) : Response :=
  let (i,t) := (init h).allocate ordinaryFunction
  (.normal (.object i),t)

def hooks (init : Memory → Memory) (act : Memory → Response) : Assignment.Closing.Hooks Cell where
  callable _ f := f == getter || f == callback
  call f self args h :=
    if self = .object receiver ∧ args = [] then
      if f = getter then obtainFn init h else if f = callback then act h else stuck h
    else stuck h

def record : Iteration.Record := ⟨receiver,.object callback⟩

def machine (init : Memory → Memory) (act : Memory → Response) :
    Iteration.Proposal.Group.Machine IteratorTrace.Registers :=
  ⟨hooks init act,record,IteratorTrace.arrayProto,root⟩

theorem captured {proto : ObjectId} {h : Memory}
    (literalNode : h.node receiver = some (source proto))
    (init : Memory → Memory) (act : Memory → Response)
    (space : (init h).nodes.length = callback) :
    (init h).node callback = none ∧
    Iteration.Captured (hooks init act) h receiver
      (.normal record,(obtainFn init h).2) := by
  have got : Get (hooks init act).call h receiver nextKey (.object receiver) 1 (obtainFn init h) :=
    ⟨_,.own literalNode (d := .accessor (some getter) none true true) rfl,.getter⟩
  have fuel : 1 ≤ h.nodes.length :=
    Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Heap.node_lt literalNode)
  have fresh : (init h).node callback = none := space ▸ (init h).allocate_fresh ordinaryFunction
  refine ⟨fresh,_,got.mono fuel,?_⟩
  change (.normal ⟨receiver,.object (init h).nodes.length⟩,(obtainFn init h).2) =
    (Objects.Completion.normal record,(obtainFn init h).2)
  rw [space]
  rfl

theorem called (init : Memory → Memory) (act : Memory → Response) (h : Memory) :
    Keyed.Constructor.call (hooks init act) h record.iterator [] record.method = act h := rfl

end JsProof.Test262.IteratorProposalGetter
