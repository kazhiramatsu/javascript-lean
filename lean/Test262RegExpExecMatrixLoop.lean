import Test262RegExpExecMatrixExecution

/-! A dense, immutable record table is traversed in its source order.
Each iteration sees a projection of the record fields and copies its
RegExp into a new lexical receiver. No assignment targets the table
or the original receiver, and no local object escapes an iteration.
The projected model forgets unreachable allocation identities. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecMatrix
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (lockWith LockedWith lockedWith)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpClosures (localVar write read_back)
open RegExpCopy (Request Pair copied Cloned cloned)
open RegExpStrictReset (initial kind paths)
open RegExpCursor (Method)
open RegExpFlags (Flag)
open RegExpTemplate (text)

structure Program where
  body : Body
  rows : List Row
  deriving Lean.ToExpr

def succeeds (r : Row) (m : Mode) := (execute r m).isSome

def trial (b : Body) (r : Row) :=
  succeeds r .basic && succeeds r .fixed && succeeds r (.changing b)

def check (p : Program) := p.rows.all (trial p.body)

inductive Loop (m : Mode) : List Row → Prop where
  | done : Loop m []
  | next : Finished r m t → Loop m rs → Loop m (r :: rs)

structure Verified (p : Program) : Prop where
  basic : Loop .basic p.rows
  fixed : Loop .fixed p.rows
  changing : Loop (.changing p.body) p.rows

theorem verified_row (h : succeeds r m = true) : ∃ t, Finished r m t := by
  unfold succeeds at h
  cases eq : execute r m with
  | none => rw [eq] at h; cases h
  | some t => exact ⟨t,finished eq⟩

theorem next (r : Row) (p : Program) (a : trial p.body r = true) (t : check p = true) :
    check ⟨p.body,r :: p.rows⟩ = true := by
  change (trial p.body r && check p) = true
  rw [a,t]; rfl

theorem checked (p : Program) (ok : check p = true) : Verified p := by
  cases p with
  | mk b rs =>
    induction rs with
    | nil => exact ⟨.done,.done,.done⟩
    | cons r rs ih =>
      obtain ⟨one,others⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨both,side⟩ := Bool.and_eq_true_iff.mp one
      obtain ⟨basic,fixed⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨_,u⟩ := verified_row basic
      obtain ⟨_,v⟩ := verified_row fixed
      obtain ⟨_,w⟩ := verified_row side
      obtain ⟨a,c,d⟩ := ih others
      exact ⟨.next u a,.next v c,.next w d⟩

theorem verified (ok : check p = true) : Verified p := checked p ok

end JsProof.Test262.RegExpExecMatrix
