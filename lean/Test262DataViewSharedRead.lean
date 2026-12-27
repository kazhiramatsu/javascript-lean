import Test262DataViewBytes

/-! Fixed SharedArrayBuffer objects are private to the running agent.
No growth, detachment, publication, Atomics or typed-array access is
in this grammar. Buffer identities and view extents use the existing
fixed store. The shared-byte interpretation is attached to the
trace, including scripts that perform reads only. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.DataViewShared
open DataViewBytes (Action)
open TypedArrayBrands (Reader Tokens)

abbrev lexAll := DataViewNumericScan.lexAll

inductive Statement where
  | share (name : String) (size : Nat)
  | action (a : Action)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def Statement.project : Statement → Action
  | .share name n => .bind name (.buffer n) true
  | .action a => a

def Statement.shared : Statement → Bool
  | .share .. => true
  | _ => false

def permitted : Action → Bool
  | .bind _ (.buffer _) _ | .bind _ (.bytes ..) _ | .bind _ (.view (.fresh _) ..) _
  | .test (.byte ..) _ => false
  | _ => true

def Statement.allowed : Statement → Bool
  | .share name n => DataViewRange.Parser.localId name && decide (n ≤ 4096)
  | .action a => permitted a

def project (p : Program) : DataViewBytes.Program := p.map Statement.project

-- Keep accessor-only programs in the dedicated construction profile.
def observation : Statement → Bool
  | .action (.test (.apply _) _) => true
  | _ => false

def eligible (p : Program) : Bool :=
  p.any Statement.shared && (p.all Statement.allowed && p.any observation)

namespace Parser

def step : Reader Statement
  | .word "var" :: .word name :: .gt :: .word "new" :: .word "SharedArrayBuffer" :: .lp :: ts
  | .word "let" :: .word name :: .gt :: .word "new" :: .word "SharedArrayBuffer" :: .lp :: ts => do
    let (n,.semi :: rest) ← TypedArrayBrands.Parser.size ts | none
    return (.share name n,rest)
  | ts => do
    let (action,rest) ← DataViewBytes.Parser.action ts
    return (.action action,rest)

def body : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (statement,rest) ← step ts
    return statement :: (← body n rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let input := ts.map Lex.Token.kind
  let p ← Parser.body input.length input
  guard (eligible p)
  return p

theorem buffer_identity (s : DataViewRange.State) (n : Nat) :
    DataViewRange.Init.eval s (.buffer n) =
      some (.object s.heap.next,{s with heap := s.heap.push (.buffer (.live n))}) ∧
    (s.heap.push (.buffer (.live n))).node s.heap.next = some (.allocated (.buffer (.live n))) ∧
    ∀ id, id < s.heap.next →
      (s.heap.push (.buffer (.live n))).node id = s.heap.node id :=
  ⟨rfl,TypedArrayBrands.fresh_node _ _,fun _ old => TypedArrayBrands.previous _ old⟩

end JsProof.Test262.DataViewShared
