import Test262TypedRABExhaustedReply

/-!
Each resize carries the same cursor and heap into the next command.
The proof that a suffix has only fresh done results holds for arbitrary
length, independently of the command list bound used by the reader.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABExhausted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open Resizable (Block Resize resized)
open DataViews (zeros)
open IteratorResize (Region owner iterator layout heap request)
open IteratorIndexed (Level)
open TypedRABLength (Shape)
open KeyedTable.Read (take word datum Reader)
open IteratorResize.Read (nat)

def checks (p : Program) (b : Block) (x : Pair) :=
  decide (p.shape.read Element.int8.bytes b.size .length = some x.count ∧
    p.shape.read Element.int8.bytes b.size .byteOffset = some x.offset)

def Checked (p : Program) (b : Block) (x : Pair) :=
  TypedGetter.Returned (p.shape.layout .int8) (.live b.size) .length
    (TypedArrayBrands.number x.count) ∧
  TypedGetter.Returned (p.shape.layout .int8) (.live b.size) .byteOffset
    (TypedArrayBrands.number x.offset)

theorem checked {p b x} (ok : checks p b x = true) : Checked p b x :=
  let h := of_decide_eq_true ok
  ⟨TypedRABLength.read h.1,TypedRABLength.read h.2⟩

def run (p : Program) (le : Bool) : List Command → Block → Level → Bool
  | [],_,w => w.cursor.source.isNone
  | .resize n::tail,b,w => decide (n ≤ b.maximum) && run p le tail (resized 0 b n) w
  | .check x::tail,b,w => checks p b x && run p le tail b w
  | .next done v::tail,b,w =>
    match ask p le b w done v with
    | none => false
    | some u => run p le tail b u

inductive Trace (p : Program) (le : Bool) : List Command → Block → Level → Prop
  | endState : w.cursor.source = none → Trace p le [] b w
  | resize : Resize 0 b n true (true,t) → Trace p le tail t w →
      Trace p le (.resize n::tail) b w
  | checks : Checked p b x → Trace p le tail b w → Trace p le (.check x::tail) b w
  | next {done : Bool} : Reply p le b w done v i u → Trace p le tail b u →
      Trace p le (.next done v::tail) b w

variable {p : Program} {le : Bool} {b : Block} {w : Level} {xs : List Command}

theorem trace (ok : run p le xs b w = true) : Trace p le xs b w := by
  induction xs generalizing b w with
  | nil =>
    apply Trace.endState
    rw [run] at ok
    cases eq : w.cursor.source with
    | none => rfl
    | some => rw [eq] at ok;cases ok
  | cons c tail ih =>
    cases c with
    | resize n =>
      obtain ⟨room,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact .resize (.transferred (of_decide_eq_true room)) (ih rest)
    | check x =>
      obtain ⟨test,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact .checks (checked test) (ih rest)
    | next done v =>
      rw [run] at ok
      cases response : ask p le b w done v with
      | none => rw [response] at ok;cases ok
      | some u =>
        rw [response] at ok
        obtain ⟨_,one⟩ := answered response
        exact .next one (ih ok)

inductive Closed : List Command → Level → Prop
  | endState {prior : Level} : Closed [] prior
  | resize : Closed tail prior → Closed (.resize n::tail) prior
  | checks : Closed tail prior → Closed (.check x::tail) prior
  | next {prior u : Level} : IteratorResult.Created prior.heap layout.object .undef true j u.heap →
      u.cursor.source = none → Closed tail u → Closed (.next true .undef::tail) prior

theorem Trace.closed (path : Trace p le xs b w) (finished : w.cursor.source = none) :
    Closed xs w := by
  induction path with
  | endState => exact .endState
  | resize _ _ ih => exact .resize (ih finished)
  | checks _ _ ih => exact .checks (ih finished)
  | next ran _ ih =>
    obtain ⟨rfl,rfl,ended,created⟩ := ran.again finished
    exact .next created ended (ih ended)

theorem after_done {v j u} (step : Reply p le b w true v j u)
    (path : Trace p le xs b u) : Closed xs u := path.closed step.closed
end JsProof.Test262.TypedRABExhausted
