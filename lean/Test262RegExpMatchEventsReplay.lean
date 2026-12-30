import Test262RegExpMatchEvents
import Lean.Elab.Term
import Lean.Meta.Tactic.AuxLemma

/-! Produce a sequence of kernel lemmas. This optional replay module
is shared by the original adapter and independent control programs.
The semantics and the checked theorem do not import it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
namespace JsProof.Test262.RegExpMatchEvents.Replay
open Lean Meta

private def encode [ToExpr α] (x : α) := Lean.ShareCommon.shareCommon (toExpr x)

private def closed (lhs rhs : Lean.Expr) (proof : Option Lean.Expr := none) : MetaM Lean.Expr := do
  let evidence ← match proof with
    | some p => pure p
    | none => mkEqRefl rhs
  return mkConst (← mkAuxLemma [] (← mkEq lhs rhs) evidence)

private def snap (x : Lean.Expr) := mkApp (mkConst ``Cuts.Ticket.snapshot) x
private def out (x : Lean.Expr) := mkApp (mkConst ``Cuts.output) x

private def loop (p : Header) (s : Site) (x : Start) (h : StringScripts.World)
    (answer : Objects.Value) (t : StringScripts.World) : MetaM Lean.Expr := do
  let a := encode p
  let b := encode s
  let c := encode x
  let u := encode (Cuts.pack h)
  let v := encode answer
  let w := encode (Cuts.pack t)
  let start := mkApp4 (mkConst ``resume) a b c (snap u)
  let final := mkApp2 (mkConst ``Cuts.answer) v w
  let some id := x.array | return ← closed start final
  let i := toExpr id
  let call := mkApp4 (mkConst ``Cuts.one) a b c i
  let remaining := mkApp4 (mkConst ``Cuts.rest) a b c i
  let mut back : List (Nat × Lean.Expr × Lean.Expr × Lean.Expr) := []
  let mut current : Objects.RegExpMatches.Cursor StringScripts.State := ⟨h,0⟩
  let mut first := u
  for n in [:budget] do
    let some (action,y) := Cuts.advance p s x id current | throwError "unsupported iteration"
    let index := toExpr n
    let source := mkApp2 call index first
    match action with
    | .again =>
      let after := encode (Cuts.pack y.heap)
      let hit ← closed source (mkApp2 (mkConst ``Cuts.more) index after)
      back := (n,first,after,hit)::back
      current := y
      first := after
    | .exit _ =>
      let last ← closed source (mkApp3 (mkConst ``Cuts.quit) index v w)
      let fuel ← mkEqRefl (toExpr (budget-n))
      let finish := mkAppN (mkConst ``Cuts.stop) #[a,b,c,i,index,first,v,w,fuel,last]
      let mut previous ← closed (mkApp2 remaining index first) final (some finish)
      for (k,l,r,hit) in back do
        let fuel ← mkEqRefl (toExpr (budget-k))
        let next := mkAppN (mkConst ``Cuts.continueLoop)
          #[a,b,c,i,toExpr k,l,r,v,w,fuel,hit,previous]
        previous ← closed (mkApp2 remaining (toExpr k) l) final (some next)
      let arr ← mkEqRefl (toExpr (some id))
      let complete := mkAppN (mkConst ``Cuts.many) #[a,b,c,i,u,v,w,arr,previous]
      return ← closed start final (some complete)
  throwError "collector budget exhausted"

def evaluate (p : Program) : MetaM Lean.Expr := do
  let b := p.header
  let a := encode b
  let some first := setup b | throwError "invalid global bindings"
  let root := encode (Cuts.pack first)
  let entered ← closed (mkApp (mkConst ``setup) a) (out (encode (some (Cuts.pack first))))
  let mut current := some first
  let mut history : List (Row × Lean.Expr × Lean.Expr × Lean.Expr) := []
  for row in p.rows do
    let some h := current | throwError "earlier failed observation"
    let before := encode (Cuts.pack h)
    let some (s,t) := prepare b row.inputs h | throwError "invalid fixture"
    let some (x,u) := openMatch b s t | throwError "failed match prelude"
    let some (.normal v,w) := resume b s x u | throwError "failed match"
    let z := finish b s x row.observe v w
    let site := encode s
    let r := encode row
    let t1 := encode (Cuts.pack t)
    let start := encode x
    let t2 := encode (Cuts.pack u)
    let value := encode v
    let t3 := encode (Cuts.pack w)
    let after := encode (z.map Cuts.pack)
    let setup ← closed (mkApp3 (mkConst ``prepare) a (encode row.inputs) (snap before))
      (mkApp2 (mkConst ``Cuts.active) site t1)
    let opened ← closed (mkApp3 (mkConst ``openMatch) a site (snap t1))
      (mkApp2 (mkConst ``Cuts.prepared) start t2)
    let ran ← loop b s x u v w
    let seen ← closed (mkApp6 (mkConst ``finish) a site start (encode row.observe) value (snap t3))
      (out after)
    let link := mkAppN (mkConst ``Cuts.combine)
      #[a,r,before,site,t1,start,t2,value,t3,after,setup,opened,ran,seen]
    let complete ← closed (mkApp3 (mkConst ``step) a (snap before) r) (out after) (some link)
    history := (row,before,after,complete)::history
    current := z
  let verdict := toExpr current.isSome
  let rem := mkApp (mkConst ``Cuts.pending) a
  let mut tail : List Row := []
  let mut proof ← closed (mkApp2 rem (encode (current.map Cuts.pack)) (encode tail)) verdict
  for (row,u,t,step) in history do
    let joint := mkAppN (mkConst ``Cuts.continueRows)
      #[a,encode row,u,t,encode tail,verdict,step,proof]
    tail := row::tail
    let someTicket := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Cuts.Ticket) u
    proof ← closed (mkApp2 rem someTicket (encode tail)) verdict (some joint)
  return mkApp5 (mkConst ``Cuts.conclude) (encode p) root verdict entered proof

end JsProof.Test262.RegExpMatchEvents.Replay
