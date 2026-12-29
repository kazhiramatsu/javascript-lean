import Test262AtomicRetryPool

/-!
Projection at the two agent keys. Shared keys alias and preserve arrival order. Split keys use byte offsets for both element widths. The count omitted on the second operation can remove at most one record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

def held (x : Agent) := Waiter.blocking x.id

def slot (m : Mode) (p : Pool) (y : Agent) :=
  match m with
  | .shared => p.queue.map held
  | .split _ => if p.queue.contains y then [held y] else []

def log (p : Pool) := p.sentList.map (fun x => Effect.wake x.id)

def target : Pool → Agent
  | .sent _ _ => .a
  | _ => .b

def batch (m : Mode) (p : Pool) :=
  AtomicNotify.select (m.request p).2 (slot m p (target p))

def same : Mode → Agent → Agent → Bool
  | .shared,_,_ => true
  | .split _,x,y => decide (x = y)

theorem same_iff : same m x y = true ↔ m.key x = m.key y := by
  cases m with
  | shared => exact iff_of_true rfl rfl
  | split v => cases x <;> cases y <;> cases v <;> decide

def after (m : Mode) (p : Pool) (y : Agent) :=
  if same m y (target p) then (batch m p).kept else slot m p y

theorem requested (m : Mode) (p : Pool) :
    (m.request p).1 = m.key (target p) := by cases m <;> cases p <;> rfl

theorem inserted (m : Mode) (ok : p.insert x = some q) :
    log p = log q ∧ ∀ y,
      (if same m y x then slot m p y ++ [held x] else slot m p y) = slot m q y := by
  cases p with
  | empty => cases ok; exact ⟨rfl,by intro y; cases y <;> cases x <;> cases m <;>
      rfl⟩
  | single w =>
    cases x <;> cases w <;> cases ok <;>
      exact ⟨rfl,by intro y; cases y <;> cases m <;> rfl⟩
  | pair | done => cases ok
  | sent w b =>
    cases b <;> cases x <;> cases w <;> cases ok <;>
      exact ⟨rfl,by intro y; cases y <;> cases m <;> rfl⟩

theorem missed (ok : p.grant m = none) :
    slot m p (target p) = [] := by
  cases p with
  | empty | done => cases m <;> rfl
  | pair => cases ok
  | single x => cases m <;> cases x <;> cases ok <;> rfl
  | sent x b =>
    cases b <;> cases m <;> cases x <;> cases ok <;> try rfl

end JsProof.Test262.AtomicRetry
