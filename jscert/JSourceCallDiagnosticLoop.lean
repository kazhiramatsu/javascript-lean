import JSourceCallDiagnosticChain
import JSourceCallPositionProbe

/-!
Recover the complete loop through the closing brace, plus the individual
condition and update expressions. Count writes when indexing commands.
An empty body and a body containing continue have different endpoints.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallDiagnostic
open CallTree (Tree Code)
open CallReader (Parsed)
open CallPosition
open CallOrder (atPath pathFor First)
open CallVisit (Probe Event Rule)
variable {source : String} {doc : Document} {q child : Code} {p : Pipe.Package}
  {path alt : List Nat} {args : List Code} {n i j : Nat}
  {x y : Flow.Val} {s : Flow.World} {a : Probe} {accepts : Rule} {cfg : Concrete.Input}

structure Block where
  loop : Loop
  closing : Nat
  jump : Bool
  deriving Repr, DecidableEq

def Block.whole (b : Block) : Span := ⟨b.loop.keyword,b.closing+1⟩
def Block.condition (b : Block) : Span := ⟨b.loop.test,b.loop.test+1⟩
def Block.update (b : Block) : Span := ⟨b.loop.assign,b.loop.stop⟩

def closeIndex (base : Nat) (jump : Bool) := base + if jump then 12 else 10

def block (doc : Document) (path : List Nat) (p : Pipe.Package) (i : Nat) :
    Option Block := do
  let some (.reset jump) := p.cmds[i]? | none
  let base := shift doc.tree path p i
  let area ← readLoop doc base
  let last ← byte doc (closeIndex base jump)
  some ⟨area,last,jump⟩

structure LoopSpan (source : String) (doc : Document) (path : List Nat)
    (p : Pipe.Package) (i : Nat) (b : Block) : Prop where
  command : p.cmds[i]? = some (.reset b.jump)
  seen : LoopLocated source doc (shift doc.tree path p i) b.loop
  last : Anchor source doc (closeIndex (shift doc.tree path p i) b.jump) .rc b.closing

variable {b : Block} {jump : Bool}

theorem LoopSpan.result (h : LoopSpan source doc path p i b) :
    block doc path p i = some b := by
  rw [block,h.command]
  simp only [h.seen.result,h.last.position]
  rfl

theorem block_total (ready : Indexed source doc)
    (found : atPath doc.tree path = some (.call p args)) (hit : p.cmds[i]? = some (.reset jump)) :
    ∃ b, block doc path p i = some b ∧ LoopSpan source doc path p i b := by
  obtain ⟨area,_,h⟩ := ready.loop found hit
  have token : (written doc.tree)[closeIndex (shift doc.tree path p i) jump]? = some .rc := by
    cases jump
    · exact command_token (j := 10) found hit rfl
    · exact command_token (j := 12) found hit rfl
  obtain ⟨last,seen⟩ := ready.anchor token
  have layout : LoopSpan source doc path p i ⟨area,last,jump⟩ := ⟨hit,h,seen⟩
  exact ⟨_,layout.result,layout⟩

theorem block_iff (ready : Indexed source doc)
    (found : atPath doc.tree path = some (.call p args)) :
    block doc path p i = some b ↔ LoopSpan source doc path p i b := by
  refine ⟨fun run => ?_,LoopSpan.result⟩
  cases hit : p.cmds[i]? with
  | none => rw [block,hit] at run; cases run
  | some cmd =>
    cases cmd with
    | write => rw [block,hit] at run; cases run
    | reset =>
      obtain ⟨_,eq,layout⟩ := block_total ready found hit
      exact Option.some.inj (eq.symm.trans run) ▸ layout

theorem token_gap {stream : Raw} {tokens : CallReader.Tokens} {tok raw : RawToken}
    {kind later : CallReader.Token} {cursor : Nat} (checked : checkBytes source cursor stream tokens = true)
    (lt : i < j) (one : stream[i]? = some tok) (two : stream[j]? = some raw)
    (typed : tokens[i]? = some kind) (right : tokens[j]? = some later) :
    tok.pos + width kind ≤ raw.pos := by
  induction stream generalizing cursor tokens i j with
  | nil => cases one
  | cons head tail ih =>
    cases tokens with
    | nil => cases typed
    | cons h t =>
      rw [checkBytes,Bool.and_eq_true] at checked
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | succ i => exact ih checked.2 (Nat.lt_of_succ_lt_succ lt) one two typed right
        | zero =>
          cases one
          cases typed
          exact (check_hit (i := j) checked.2 two right).1

theorem separated {k l : CallReader.Token} {u v : Nat} (ready : Indexed source doc)
    (a : Anchor source doc i k u) (b : Anchor source doc j l v) (lt : i < j) :
    u + width k ≤ v := by
  obtain ⟨_,one,_,rfl⟩ := a.occurrence
  obtain ⟨_,two,_,rfl⟩ := b.occurrence
  exact token_gap ready.checked lt one two a.token b.token

theorem LoopSpan.valid (h : LoopSpan source doc path p i b) (ready : Indexed source doc) :
    b.whole.Valid source ∧ b.condition.Valid source ∧ b.update.Valid source ∧
    b.whole.start < b.condition.start ∧ b.condition.stop ≤ b.update.start ∧
    b.update.stop ≤ b.whole.stop := by
  have bounds := h.seen.order ready
  have endAt := h.last.bound
  have literal_lt := separated ready h.seen.literal h.last (by
    simp only [closeIndex]; split <;> omega)
  change b.loop.literal + 5 ≤ _ at literal_lt
  change b.closing + 1 ≤ _ at endAt
  simp only [Span.Valid,Block.whole,Block.condition,Block.update,Loop.stop] at *
  omega

end JsProof.JSCert.Source.CallDiagnostic

#print axioms JsProof.JSCert.Source.CallDiagnostic.LoopSpan.result
#print axioms JsProof.JSCert.Source.CallDiagnostic.block_total
#print axioms JsProof.JSCert.Source.CallDiagnostic.block_iff
#print axioms JsProof.JSCert.Source.CallDiagnostic.token_gap
#print axioms JsProof.JSCert.Source.CallDiagnostic.separated
#print axioms JsProof.JSCert.Source.CallDiagnostic.LoopSpan.valid
