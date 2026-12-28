import ObjectRegExpBehind

/-! Lookup and conversion of lastIndex precede the search. The layout
is used to publish the array. Its empty field is never executed. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpBehind
open Values (Text Number)
open Outcome (after Follows)
open RegExpUnit (Ops)
open RegExpExec (lastKey)
open RegExpCore (AnswerId)
variable {S : Type} {ops : Ops S} {p : Rule} {s : Text} {h : Heap S} {i : ObjectId}

def publish (ops : Ops S) (p : Rule) (s : Text) (i : ObjectId) (_n : Number) (h : Heap S) :=
  let r := p.find s
  if RegExpUnicode.forward r then RegExpNames.publish ops p.layout s i r h else none

def Published (ops : Ops S) (p : Rule) (s : Text) (i : ObjectId) (_n : Number) (h : Heap S)
    (out : Outcome S AnswerId) :=
  ∃ r, Selected p s r ∧ RegExpUnicode.forward r = true ∧ RegExpNames.Published ops p.layout s i r h out

theorem publish_iff :
    publish ops p s i n h = some out ↔ Published ops p s i n h out := by
  have small : (1 : Nat) < Arrays.maxLength := by decide
  dsimp only [publish]
  constructor
  · split
    next ok => exact fun hit =>
      ⟨_,search_iff.mp rfl,ok,(RegExpNames.publish_iff (p := p.layout) small).mp hit⟩
    next => intro no;cases no
  · rintro ⟨r,selected,ordered,done⟩
    rw [search_iff.mpr selected,ite_eq_left ordered]
    exact (RegExpNames.publish_iff (p := p.layout) small).mpr done

def supported (p : Rule) (s : Text) :=
  (!p.fold || s.all (· < 128)) && RegExpUnicode.allowed p.layout.code s

def run (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text) :=
  if supported p s then
    after (get ops.getter h i lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) (publish ops p s i)
  else none

def Executed (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text) :=
  fun out => supported p s = true ∧
    Follows (Get ops.getter h i lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        (Published ops p s i)) out

theorem run_iff : run ops p h i s = some out ↔ Executed ops p h i s out := by
  rw [run,Executed]
  split
  next ok =>
    rw [and_iff_right ok]
    exact Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => publish_iff
  next no =>
    constructor
    · intro eq;cases eq
    · exact fun hit => False.elim (no hit.1)

theorem unique (a : Executed ops p h i s x) (b : Executed ops p h i s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Objects.RegExpBehind
