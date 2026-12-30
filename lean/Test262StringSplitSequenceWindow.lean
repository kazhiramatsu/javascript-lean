import Test262StringSplitSequenceSession

/-! A single block may be subdivided again into exact loop chunks.
When no session is available we keep the original full action,
including the empty-string branch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

namespace JsProof.Test262.StringSplitSequence.Window
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringScripts (World State getter proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open Strings.Composition (text)
open RegExpIterator (globalId functionPrototype)
open RegExpTextSeparator (initial Source methodId)
open RegExpNumberSplit (Mark Session atMark width)
open PostTest.Piece (chunk)
open WorldReplay (Delta checkpoint)

structure Task where
  state : World
  items : List Row
  target : World

def task (nodes : Prefix) (rs : List Row) (ds : List Delta) (i : Nat) : Task :=
  ⟨checkpoint (resumeAt nodes) ds i,(rs.drop (i*1)).take 1,checkpoint (resumeAt nodes) ds (i+1)⟩

def focus (b : Task) : Option (Row × Session) :=
  match b.items with
  | [r] => (startSession b.state r).map (fun x => (r,x))
  | _ => none

def current (b : Task) (ms : List Mark) (k : Nat) :=
  (focus b).map fun (_,x) => atMark x ms k

def advance (b : Task) (ms : List Mark) (k : Nat) := do
  let (_,x) ← focus b
  chunk x.step width (atMark x ms k)

def pending (b : Task) (ms : List Mark) (k : Nat) :=
  match focus b with
  | some (r,x) => finish x r (atMark x ms k)
  | none => run b.state b.items

theorem previous (hit : advance b ms k = current b ms (k+1))
    (later : pending b ms (k+1) = some b.target) : pending b ms k = some b.target := by
  unfold pending at *
  unfold advance current at hit
  cases found : focus b with
  | none => rw [found] at later;exact later
  | some p =>
    obtain ⟨r,x⟩ := p
    rw [found] at hit later
    exact (resumed (x := x) (f := atMark x ms k) (g := atMark x ms (k+1))
      (k := width) hit r).trans later

theorem first (b : Task) (ms : List Mark) : pending b ms 0 = run b.state b.items := by
  rw [pending]
  cases found : focus b with
  | none => rfl
  | some p =>
    obtain ⟨r,x⟩ := p
    have facts : b.items = [r] ∧ startSession b.state r = some x := by
      unfold focus at found
      split at found
      next row eq =>
        cases now : startSession b.state row with
        | none => rw [now] at found;cases found
        | some y =>
          rw [now] at found
          cases found
          exact ⟨eq,now⟩
      next => cases found
    rw [facts.1]
    unfold run
    rw [WorldReplay.run,linked facts.2]
    change finish x r x.first = (finish x r x.first).bind (fun h => run h [])
    cases finish x r x.first <;> rfl

theorem complete {nodes : Prefix} {rows : List Row} {ds : List Delta} {n : Nat}
    (all : pending (task nodes rows ds n) ms 0 = some (task nodes rows ds n).target) :
    Block nodes rows ds n := by rw [first] at all;exact all

end JsProof.Test262.StringSplitSequence.Window
