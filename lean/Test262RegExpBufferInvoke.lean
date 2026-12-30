import Test262RegExpBufferCreate

/-! A pure search witness can be replayed against any unmodified
holder, including one that has already been used. Stateful calls
commit the new lastIndex before materializing the result array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpBufferCall
open Objects RegExpBuffer
open Values (Text Number)
open RegExpExec (lastKey)
open StringScripts (World getter)
open RegExpSteps (ops)
open RegExpTemplate (path text)
open RegExpMatch (Resolved)
open RegExpCore (AnswerId Materialized Hit Result last)
open StringFlags (prototype)
open RegExpCore (Committed materialize materialize_iff)
open RegExpUnicode (allowed forward)

def selectHit (p : Rule) (s : Text) (n : Nat) : Option RegExpCore.Result :=
  if allowed p.header s then
    let r := RegExpBuffer.search .ecma2025 p s (.ofNat n)
    if forward r then some r else none
  else none

structure Chosen (p : Rule) (s : Text) (n : Nat) (r : RegExpCore.Result) : Prop where
  valid : allowed p.header s = true
  attempt : Selected .ecma2025 p s (.ofNat n) r
  fits : last r ≤ s.length
  ordered : forward r = true

theorem selected {p s n r} (ok : selectHit p s n = some r) : Chosen p s n r := by
  unfold selectHit at ok
  split at ok
  next size =>
    dsimp only at ok
    split at ok
    next proper =>
      cases ok
      exact ⟨size,search_iff.mp rfl,exact_end (search_iff.mp rfl),proper⟩
    next => cases ok
  next => cases ok

def finalIndex (p : Rule) (n : Nat) (r : RegExpCore.Result) :=
  if p.header.stateful then last r else n

theorem allocate (s : Text) (r : RegExpCore.Result) (h : World) :
    ∃ a t, Materialized ops.arrayPrototype s 0 h r (.normal a,t) ∧
      (∀ {i o}, h.node i = some o → t.node i = some o) := by
  cases r with
  | none => exact ⟨none,h,.absent,fun old => old⟩
  | some hit =>
    let arr := RegExpCore.array ops.arrayPrototype s 0 hit
    let i := (h.allocate arr).1
    let t := (h.allocate arr).2
    have ok : Materialized ops.arrayPrototype s 0 h (some hit) (.normal (some i),t) :=
      (materialize_iff (by decide)).mp rfl
    exact ⟨_,_,ok,fun old => Heap.allocate_preserves old arr⟩

variable {p : Rule} {s : Text} {n : Nat} {r : RegExpCore.Result} {h : World} {i : ObjectId}

def Frame (h : World) (i : ObjectId) (t : World) :=
  ∀ {j o}, j ≠ i → h.node j = some o → t.node j = some o

theorem commit (old : h.node i = some (holder n)) (s : Text) (p : Rule) (r : RegExpCore.Result) :
    ∃ a t, Committed ops p.header s i r h (.normal a,t) ∧
      t.node i = some (holder (finalIndex p n r)) ∧
      Frame h i t ∧ ∃ u, Materialized ops.arrayPrototype s 0 u r (.normal a,t) := by
  cases eq : p.header.stateful with
  | false =>
    obtain ⟨a,t,mat,arr⟩ := allocate s r h
    exact ⟨a,t,by rw [Committed,ite_eq_right (by rw [eq];decide)];exact mat,
      by rw [finalIndex,eq];exact arr old,(fun _ x => arr x),⟨_,mat⟩⟩
  | true =>
    obtain ⟨a,t,mat,arr⟩ := allocate s r (h.setNode i (holder (last r)))
    refine ⟨a,t,?_,?_,?_,⟨_,mat⟩⟩
    · rw [Committed,ite_eq_left eq]
      exact .normal (a := true) (write old (last r)) mat
    · rw [finalIndex,ite_eq_left eq]
      exact arr (Heap.node_setNode old _)
    · intro j o ne same
      exact arr ((h.node_setNode_other ne _).trans same)

theorem Chosen.execute (ok : Chosen p s n r) (old : h.node i = some (holder n)) :
    ∃ a t, Executed .ecma2025 ops p h i s (.normal a,t) ∧
      t.node i = some (holder (finalIndex p n r)) ∧
      Frame h i t ∧ ∃ u, Materialized ops.arrayPrototype s 0 u r (.normal a,t) := by
  obtain ⟨a,t,done,after⟩ := commit old s p r
  refine ⟨a,t,⟨ok.valid,.normal (read old) (.normal (a := .ofNat n) ?_
    ⟨r,ok.attempt,ok.ordered,done⟩)⟩,after⟩
  exact Strings.coerce_iff.mp rfl

end JsProof.Test262.RegExpBufferCall
