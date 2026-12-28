import ObjectRegExpNamedSearch

/-! Non-global, non-sticky named execution still observes lastIndex.
Read and convert it before running the case-sensitive matcher, with
no write on success or failure. Only the layout is needed after the
search, when exposing captures in the result array. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpNamedContext
open Values (Text Number)
open Outcome (after Follows)
open RegExpUnit (Ops)
open RegExpExec (lastKey)
open RegExpCore (AnswerId)
variable {S : Type} {ops : Ops S} {p : Program} {s : Text} {h : Heap S} {i : ObjectId}

def publish (ops : Ops S) (p : Program) (s : Text) (i : ObjectId) (_n : Number) (h : Heap S) :=
  let r := p.find s
  if RegExpUnicode.forward r then RegExpNames.publish ops p.layout s i r h else none

def Published (ops : Ops S) (p : Program) (s : Text) (i : ObjectId) (_n : Number) (h : Heap S)
    (out : Outcome S AnswerId) :=
  ∃ r, Selected p s r ∧ RegExpUnicode.forward r = true ∧ RegExpNames.Published ops p.layout s i r h out

theorem publish_iff (small : p.names.length < Arrays.maxLength) :
    publish ops p s i n h = some out ↔ Published ops p s i n h out := by
  dsimp only [publish]
  constructor
  · split
    next ok => exact fun hit =>
      ⟨_,search_iff.mp rfl,ok,(RegExpNames.publish_iff (p := p.layout) small).mp hit⟩
    next => intro no;cases no
  · rintro ⟨r,selected,ordered,done⟩
    rw [search_iff.mpr selected,ite_eq_left ordered]
    exact (RegExpNames.publish_iff small).mpr done

def supported (p : Program) (s : Text) :=
  p.body.caseSensitiveOnly && RegExpUnicode.allowed p.layout.code s

def run (ops : Ops S) (p : Program) (h : Heap S) (i : ObjectId) (s : Text) :=
  if supported p s then
    after (get ops.getter h i lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) (publish ops p s i)
  else none

def Executed (ops : Ops S) (p : Program) (h : Heap S) (i : ObjectId) (s : Text) :=
  fun out => supported p s = true ∧
    Follows (Get ops.getter h i lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        (Published ops p s i)) out

theorem run_iff : run ops p h i s = some out ↔ Executed ops p h i s out := by
  rw [run,Executed]
  split
  next ok =>
    have allowed := (Bool.and_eq_true_iff.mp ok).2
    have small : p.names.length < Arrays.maxLength :=
      (of_decide_eq_true (Bool.and_eq_true_iff.mp allowed).2).2.1
    rw [and_iff_right ok]
    exact Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => publish_iff small
  next no =>
    constructor
    · intro eq;cases eq
    · exact fun hit => False.elim (no hit.1)

theorem unique (a : Executed ops p h i s x) (b : Executed ops p h i s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem ordinary (ops : Ops S) (body : RegExpCore.Pattern) (names : RegExpNames.Names)
    (u : Bool) (s : Text) (i : ObjectId) (n : Number) (h : Heap S) :
    publish ops (lift body names u) s i n h =
      RegExpNames.search ops ⟨body,names,false,u⟩ s i n h := by
  dsimp only [publish,RegExpNames.search]
  cases u
  · rw [legacy _ _ _ n];rfl
  · rw [unicode _ _ _ n];rfl

end JsProof.Objects.RegExpNamedContext
