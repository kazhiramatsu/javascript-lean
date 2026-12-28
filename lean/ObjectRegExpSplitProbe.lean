import ObjectRegExpSplitSeparator
import ObjectRegExpMatches

/-! ECMA-262 (2025) §22.2.6.14 step 19. A strict write to lastIndex
precedes each dynamic execution. A non-null result triggers a fresh
read of lastIndex. A miss and an end offset equal to p both advance
q while keeping the beginning of the pending substring unchanged. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open RegExpExec (Ops advance lastKey)
open RegExpQuery (strictWrite Written)
open RegExpReplace (number NumberRead number_iff)
open ArraySearch (truncate toLength)
open Outcome (after Follows)
open Values (Number)
variable {S : Type} {ops : Ops S} {q : Request} {x : Cursor} {h : Heap S} {i : Nat}

def skip (q : Request) (x : Cursor) :=
  {x with index := advance q.subject x.index q.full}

def stopAt (q : Request) (n : Number) := min (toLength (truncate n)) q.subject.length

def consume (ops : Ops S) (q : Request) (x : Cursor) (i : Nat) (n : Number) (h : Heap S) :=
  if stopAt q n = x.prev then some (.normal (some (skip q x)),h)
  else separator ops q x i (stopAt q n) h

def Consumed (ops : Ops S) (q : Request) (x : Cursor) (i : Nat) (n : Number)
    (h : Heap S) (out : Reply S) :=
  if stopAt q n = x.prev then (.normal (some (skip q x)),h) = out
  else Separator ops q x i (stopAt q n) h out

theorem consume_iff : consume ops q x i n h = some out ↔ Consumed ops q x i n h out := by
  rw [consume,Consumed]
  split
  · exact ⟨Option.some.inj,congrArg some⟩
  · exact separator_iff

def accept (ops : Ops S) (q : Request) (x : Cursor) : Option ObjectId → Heap S → Option (Reply S)
  | none,h => some (.normal (some (skip q x)),h)
  | some i,h => after (number ops h q.splitter lastKey) (consume ops q x i)

def Accepted (ops : Ops S) (q : Request) (x : Cursor) : Option ObjectId → Heap S → Reply S → Prop
  | none,h,out => (.normal (some (skip q x)),h) = out
  | some i,h,out => Follows (NumberRead ops h q.splitter lastKey) (Consumed ops q x i) out

theorem accept_iff : accept ops q x result h = some out ↔ Accepted ops q x result h out := by
  cases result with
  | none => exact ⟨Option.some.inj,congrArg some⟩
  | some i =>
    rw [accept,Accepted]
    exact Outcome.after_iff (fun _ => number_iff) fun _ _ => consume_iff

def cursorValue (x : Cursor) := Value.primitive (.number (.ofNat x.index))

def probe (ops : Ops S) (q : Request) (x : Cursor) (h : Heap S) :=
  after (strictWrite ops h q.splitter (cursorValue x)) fun _ t =>
    after (RegExpExec.run ops t q.splitter q.subject) (accept ops q x)

def Probe (ops : Ops S) (q : Request) (x : Cursor) (h : Heap S) :=
  Follows (Written ops h q.splitter (cursorValue x)) fun _ t =>
    Follows (RegExpExec.Executes ops t q.splitter q.subject) (Accepted ops q x)

theorem probe_iff : probe ops q x h = some out ↔ Probe ops q x h out :=
  Outcome.after_iff (fun _ => RegExpQuery.strict_iff) fun _ _ =>
    Outcome.after_iff (fun _ => RegExpExec.run_iff) fun _ _ => accept_iff

theorem rejected (failed : Written ops h q.splitter (cursorValue x) (.typeError,t)) :
    probe ops q x h = some (.typeError,t) :=
  probe_iff.mpr (.typeError failed)

theorem miss (set : Written ops h q.splitter (cursorValue x) (.normal (),t))
    (absent : RegExpExec.Executes ops t q.splitter q.subject (.normal none,u)) :
    probe ops q x h = some (.normal (some (skip q x)),u) :=
  probe_iff.mpr (.normal set (.normal absent rfl))

theorem stationary (set : Written ops h q.splitter (cursorValue x) (.normal (),t))
    (found : RegExpExec.Executes ops t q.splitter q.subject (.normal (some i),u))
    (read : NumberRead ops u q.splitter lastKey (.normal n,w))
    (same : stopAt q n = x.prev) :
    probe ops q x h = some (.normal (some (skip q x)),w) := by
  refine probe_iff.mpr (.normal set (.normal found ?_))
  rw [Accepted]
  exact .normal read (by rw [Consumed,ite_eq_left same])

theorem skip_progress (q : Request) (x : Cursor) :
    x.index < (skip q x).index ∧ (skip q x).prev = x.prev ∧ (skip q x).count = x.count := by
  refine ⟨?_,rfl,rfl⟩
  rw [skip]
  dsimp only
  rw [advance]
  split
  · exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  · exact Nat.lt_succ_self _

end JsProof.Objects.RegExpSplit
