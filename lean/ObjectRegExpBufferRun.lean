import ObjectRegExpBufferSearch

/-! LastIndex access, conversion, strict writes and match construction
use the ordinary RegExp operations. A successful raw range with its
end before the requested start is deliberately left unresolved. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Objects.RegExpBuffer
open Values (Text Number)
open RegExpCore (Cursor Matcher Forward Before)
open RegExpDirections (Dir align Aligned)

open RegExpUnicode (Edition allowed forward)
open Outcome (after Follows)
open RegExpExec (lastKey)
open RegExpUnit (Ops)
open RegExpCore (AnswerId commit Committed commit_iff)

variable {S : Type}

def publish (book : Edition) (ops : Ops S) (p : Rule) (s : Text)
    (i : ObjectId) (v : Number) (h : Heap S) :=
  let r := search book p s v
  if forward r then commit ops p.header s i r h else none

def Published (book : Edition) (ops : Ops S) (p : Rule) (s : Text)
    (i : ObjectId) (v : Number) (h : Heap S) (out : Outcome S AnswerId) :=
  ∃ r, Selected book p s v r ∧ forward r = true ∧ Committed ops p.header s i r h out

def run (book : Edition) (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text) :=
  if allowed p.header s then
    after (get ops.getter h i lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) (publish book ops p s i)
  else none

def Executed (book : Edition) (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text)
    (out : Outcome S AnswerId) :=
  allowed p.header s = true ∧
    Follows (Get ops.getter h i lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        (Published book ops p s i)) out

variable {ops : Ops S} {p : Rule} {s : Text} {h : Heap S} {i : ObjectId}
  {book : Edition} {v : Number}

theorem publish_iff (small : p.header.captures < Arrays.maxLength) :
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

end JsProof.Objects.RegExpBuffer
