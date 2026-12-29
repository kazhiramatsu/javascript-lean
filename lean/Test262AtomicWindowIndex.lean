import Test262AtomicSuspendQueue
import Test262AtomicViewsBoundary

/-!
ToIndex consumes the worker’s generated value twice using the same receiver. Both the store and wait validate their kind and bounds before observing the identical aligned byte position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWindow
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected)
open AtomicViews (Generator span layout indexOf)
open AtomicSuspend (finish2023 mismatch timed)
open AtomicImmediate (choose omitted)

abbrev Events := List AtomicNotify.Event

def trace : Generator → Events
  | .object .callFirst => [.exotic,.valueOf,AtomicViews.call]
  | .object .callSecond => [.exotic,.valueOf,.toString,AtomicViews.call]
  | .object .password => [.exotic,.valueOf,AtomicViews.call,.toString,AtomicViews.call,.tag]
  | _ => []

/-- The call result is computed once. Both built-ins convert that same result.
    Match the concrete dispatch steps, including the non-callable data property. -/
def convert (g : Generator) : Option (Number × Events) :=
  match g with
  | .object s => AtomicViews.converted s
  | other => other.raw.map (·,[])

theorem dispatched (g : Generator) :
    ∃ n, convert g = some (n,trace g) ∧ AtomicAccess.numberIndex n = .ok g.index := by
  have got := g.indexed
  cases raw : g.raw <;> rw [raw] at got
  · cases got
  next n =>
    refine ⟨n,?_,Option.some.inj got⟩
    cases g with
    | object s =>
      change (AtomicViews.converted s).map Prod.fst = some n at raw
      change AtomicViews.converted s = _
      cases s with
      | password => rw [AtomicViews.password] at raw ⊢; cases raw; rfl
      | callFirst => rw [AtomicViews.first] at raw ⊢; cases raw; rfl
      | callSecond => rw [AtomicViews.second] at raw ⊢; cases raw; rfl
    | _ => rw [convert,raw] <;> first | rfl | intro _ bad; cases bad

def request (n : Number) (calls : Events) : AtomicAccess.Request Events :=
  fun log => (AtomicAccess.numberIndex n,log ++ calls)

def access (op : AtomicAccess.Op) (n : Number) (events : Events) (log : Events) :=
  AtomicAccess.access op ⟨some (layout .int32 true),true⟩ (request n events) log

def address (g : Generator) : AtomicAccess.Location :=
  ⟨layout .int32 true,g.index,g.index*4+32⟩

theorem reaches {op : AtomicAccess.Op} (ok : op = .store ∨ op = .wait)
    (g : Generator) (index : AtomicAccess.numberIndex n = .ok g.index) (xs : Events) :
    access op n (trace g) xs = (.ok (address g),xs ++ trace g) := by
  apply AtomicAccess.reached_iff.mpr
  exact ⟨⟨layout .int32 true,20⟩,g.index,by rcases ok with rfl|rfl <;> rfl,
    by rw [request,index],g.bound,rfl⟩

structure Twice (g : Generator) (log : Events) : Prop where
  within : g.index < 20
  position : (address g).offset + 4 ≤ 1024
  same : ∃ n, convert g = some (n,trace g) ∧ AtomicAccess.numberIndex n = .ok g.index ∧
    access .store n (trace g) log = (.ok (address g),log ++ trace g) ∧
    convert g = some (n,trace g) ∧
    access .wait n (trace g) (log ++ trace g) = (.ok (address g),(log ++ trace g) ++ trace g)

theorem both_accesses (g : Generator) (log : Events) : Twice g log := by
  obtain ⟨n,c,i⟩ := dispatched g
  exact ⟨g.bound,(AtomicViews.within .int32 false g.bound).1,n,c,i,
    reaches (.inl rfl) g i _,c,reaches (.inr rfl) g i _⟩

theorem signed_zero :
    convert .negativeZero = some (.negZero,[]) ∧
    convert .minusText = some (.negZero,[]) ∧
    AtomicAccess.numberIndex .negZero = .ok 0 := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

end JsProof.Test262.AtomicWindow
