import ObjectRegExpUnicodeSearch

/-! The full-Unicode matcher still observes the raw lastIndex
before choosing a starting point. Set on a failed stateful search
resets lastIndex. A successful match commits the exclusive UTF-16
end and materializes the captures in an ordinary array. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpUnicode
open Values (Text Number)
open Outcome (after Follows)
open RegExpExec (lastKey)
open RegExpUnit (Ops)
open RegExpCore (Code Hit AnswerId commit Committed commit_iff)

def allowed (p : Code) (s : Text) : Bool :=
  checked s && decide (s.length ≤ ArraySearch.limit ∧ p.captures < Arrays.maxLength ∧ p.fold = false)

-- In particular, the 2025 text may not supply a valid match range
-- for an empty match requested from the middle of a pair.
def forward : Option Hit → Bool
  | none => true
  | some r => decide (r.start.index ≤ r.stop.index)

variable {S : Type}

def publish (book : Edition) (ops : Ops S) (p : Code) (s : Text)
    (i : ObjectId) (v : Number) (h : Heap S) :=
  let r := search book p s v
  if forward r then commit ops p s i r h else none

def Published (book : Edition) (ops : Ops S) (p : Code) (s : Text)
    (i : ObjectId) (v : Number) (h : Heap S) (out : Outcome S AnswerId) :=
  ∃ r, Selected book p s v r ∧ forward r = true ∧ Committed ops p s i r h out

def run (book : Edition) (ops : Ops S) (p : Code) (h : Heap S) (i : ObjectId) (s : Text) :=
  if allowed p s then
    after (get ops.getter h i lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) (publish book ops p s i)
  else none

def Executed (book : Edition) (ops : Ops S) (p : Code) (h : Heap S) (i : ObjectId) (s : Text)
    (out : Outcome S AnswerId) :=
  allowed p s = true ∧
    Follows (Get ops.getter h i lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        (Published book ops p s i)) out

variable {ops : Ops S} {p : Code} {s : Text} {h : Heap S} {i : ObjectId}
  {book : Edition} {v : Number}

theorem publish_iff (small : p.captures < Arrays.maxLength) :
    publish book ops p s i v h = some out ↔ Published book ops p s i v h out := by
  dsimp only [publish]
  constructor
  · split
    next ok => exact fun hit => ⟨_,search_iff.mp rfl,ok,(commit_iff small).mp hit⟩
    next => intro no;cases no
  · rintro ⟨r,selected,ordered,done⟩
    rw [search_iff.mpr selected,ite_eq_left ordered]
    exact (commit_iff small).mpr done

theorem run_iff :
    run book ops p h i s = some out ↔ Executed book ops p h i s out := by
  rw [run,Executed]
  split
  next ok =>
    have small := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).2.1
    rw [and_iff_right ok]
    exact Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => publish_iff small
  next no =>
    constructor
    · intro eq;cases eq
    · exact fun hit => False.elim (no hit.1)

theorem unique (a : Executed book ops p h i s x) (b : Executed book ops p h i s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem supported (hit : Executed book ops p h i s out) :
    Text.Representable s ∧ p.captures < Arrays.maxLength ∧ p.fold = false := by
  obtain ⟨units,info⟩ := Bool.and_eq_true_iff.mp hit.1
  obtain ⟨bound,small,off⟩ := of_decide_eq_true info
  exact ⟨⟨valid units,bound⟩,small,off⟩

theorem publish_agrees (same : search .ecma2025 p s v = search .pairStart p s v)
    (ops : Ops S) (i : ObjectId) (h : Heap S) :
    publish .ecma2025 ops p s i v h = publish .pairStart ops p s i v h := by
  rw [publish,publish,same]

end JsProof.Objects.RegExpUnicode
