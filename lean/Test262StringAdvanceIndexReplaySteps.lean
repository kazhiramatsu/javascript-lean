import Test262StringAdvanceIndexRender
import Lean.Elab.Term
import Lean.Meta.Tactic.AuxLemma
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
namespace JsProof.Test262.StringAdvanceIndex.Replay
open Lean Meta
open Objects
open Values (Text)
open StringFlags (Realm)
open StringScripts (World)

def packed (r : Realm) := StringAdvanceIndex.snapshot r

def snapshot (r : Realm) : Lean.Expr := Lean.ShareCommon.shareCommon (toExpr (packed r))

def sameHeap (u : Realm) (h : World) := snapshot {u with heap := h}

def checkpoint (prf : Lean.Expr) : MetaM Lean.Expr := do
  return mkConst (← mkAuxLemma [] (← inferType prf) prf)

def discharge (initial : Lean.Expr) (n : Nat) : MetaM Lean.Expr := do
  let mut e := initial
  for _ in [:n] do
    let .forallE _ dom _ _ ← whnf (← inferType e) | throwError "missing premise"
    let some (_,_,rhs) := dom.eq? | throwError "missing equation"
    let valid := mkConst (← mkAuxLemma [] dom (← mkEqRefl rhs))
    e := mkApp e valid
  return e

/-- Every step is checked in a fresh kernel equation. The original budget
and the exact cursor at each boundary are indices of the resulting proof. -/
def trace {σ β : Type} [ToExpr β] (f : PostTest.Step σ (Objects.Completion β))
    (op : Lean.Expr) (n : Nat) (initialState : σ) (encode : σ → Lean.Expr) :
    MetaM (Lean.Expr × σ) := do
  let mut x := initialState
  let mut k := n
  let mut prior : List (Nat × Lean.Expr) := []
  while k > 0 do
    let some (code,y) := f x | throwError "unknown post-test step"
    k := k - 1
    match code with
    | .again =>
      prior := (k,encode x)::prior
      x := y
    | .exit (.normal v) =>
      let mut start := encode x
      let last := encode y
      let value ← mkAppM ``Objects.Completion.normal #[toExpr v]
      let a ← inferType start
      let b ← inferType value
      let terminal := mkAppN (mkConst ``leave) #[a,b,op,toExpr k,start,last,value]
      let mut proof ← checkpoint (← discharge terminal 1)
      for (fuel,first) in prior do
        let link := mkAppN (mkConst ``again) #[a,b,op,toExpr fuel,first,start,last,value]
        proof ← checkpoint (mkApp (← discharge link 1) proof)
        start := first
      return (proof,y)
    | .exit _ => throwError "abrupt loop"
  throwError "exhausted loop budget"

def splitting (p : Plan) (u : Realm) (s : Text) (v : Objects.Value) (h : World) :
    MetaM Lean.Expr := do
  let r := packed u
  let some (.normal m,k) := construct p r | throwError "unknown clone"
  let (a,w) := newArray p r (packed {u with heap := k})
  let op := mkAppN (mkConst ``splitStep) #[toExpr p,snapshot u,toExpr s,toExpr m.id,toExpr a]
  let (done,y) ← trace (splitStep p r s m.id a) op ((splitter p r).iterations s)
    (RegExpSplit.first w) (fun z => mkApp4 (mkConst ``splitCursor)
      (sameHeap u z.2) (toExpr z.1.prev) (toExpr z.1.index) (toExpr z.1.count))
  let header := mkAppN (mkConst ``StringAdvanceIndex.split_complete)
    #[toExpr p,snapshot u,toExpr s,toExpr m.id,sameHeap u k,toExpr a,sameHeap u w,
      toExpr v,sameHeap u h,toExpr y.1.prev,toExpr y.1.index,toExpr y.1.count]
  checkpoint (mkApp (← discharge header 7) done)

def single (before : Lean.Expr) (current : Realm) (q : Row) (after : Lean.Expr) :
    MetaM Lean.Expr := do
  let some (p,u) := ready current q | throwError "failed to resolve symbol method"
  let some (.normal v,t) := applyTo p u q | throwError "failed to invoke builtin"
  let outer := mkAppN (mkConst ``StringAdvanceIndex.checked)
    #[before,toExpr q,toExpr p,snapshot u,toExpr v,sameHeap u t,after]
  let args ← discharge (Lean.ShareCommon.shareCommon outer) 1
  let acted ← match q.action with
    | .split =>
      if q.subject.isEmpty then discharge args 1
      else do pure (mkApp args (← splitting p u q.subject v t))
    | .replace r => do
      let some (.normal ids,k) := selected p u q.subject | throwError "failed match collection"
      let action := mkAppN (mkConst ``StringAdvanceIndex.replaced)
        #[toExpr p,snapshot u,toExpr q.subject,toExpr r,toExpr ids,sameHeap u k,toExpr v,sameHeap u t]
      pure (mkApp args (← checkpoint (← discharge action 6)))
    | .matching => discharge args 1
  checkpoint (← discharge acted 2)

end JsProof.Test262.StringAdvanceIndex.Replay
