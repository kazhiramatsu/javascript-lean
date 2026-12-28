import ObjectRegExpNamedArray
import ObjectRegExpUnicode

/-! ECMA-262 (2025) §22.2.7.2. Reuse the existing code-unit and
code-point searches, the latter restoring capture text in UTF-16. A
failed strict lastIndex write stops before either array is allocated. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpNames
open Values (Text Number)
open Outcome (after Follows)
open RegExpCore (Code Hit AnswerId last Written)
open RegExpUnit (Ops)
open RegExpExec (lastKey)

structure Program where
  body : RegExpCore.Pattern
  names : Names
  global : Bool
  unicode : Bool
  deriving Lean.ToExpr, Repr

def Program.code (p : Program) : Code :=
  ⟨p.body,p.names.length,p.global,false,false⟩

def Program.find (p : Program) (s : Text) (v : Number) :=
  if p.unicode then RegExpUnicode.search .ecma2025 p.code s v else p.code.seek s v

def Program.Found (p : Program) (s : Text) (v : Number) (r : Option Hit) :=
  if p.unicode then RegExpUnicode.Selected .ecma2025 p.code s v r else p.code.Selected s v r

variable {S : Type} {ops : Ops S} {p : Program} {s : Text} {h : Heap S} {i : ObjectId}

theorem find_iff : p.find s v = r ↔ p.Found s v r := by
  rw [Program.find,Program.Found]
  split
  · exact RegExpUnicode.search_iff
  · exact RegExpCore.seek_iff

def publish (ops : Ops S) (p : Program) (s : Text) (i : ObjectId) (r : Option Hit) (h : Heap S) :=
  if p.global then
    after (RegExpCore.write ops i (last r) h) fun ok t =>
      some (if ok then build ops.arrayPrototype s p.names r t else (.typeError,t))
  else some (build ops.arrayPrototype s p.names r h)

def Published (ops : Ops S) (p : Program) (s : Text) (i : ObjectId) (r : Option Hit) (h : Heap S)
    (out : Outcome S AnswerId) :=
  if p.global then
    Follows (Written ops i (last r) h) (fun ok t result =>
      if ok then Built ops.arrayPrototype s p.names t r result
      else (Completion.typeError,t) = result) out
  else Built ops.arrayPrototype s p.names h r out

theorem publish_iff (small : p.names.length < Arrays.maxLength) :
    publish ops p s i r h = some out ↔ Published ops p s i r h out := by
  rw [publish,Published]
  split
  · apply Outcome.after_iff (fun _ => set_iff.symm)
    intro ok t
    cases ok with
    | false => exact ⟨Option.some.inj,congrArg some⟩
    | true => exact ⟨fun eq => (built_iff small).mp (Option.some.inj eq),
        fun hit => congrArg some ((built_iff small).mpr hit)⟩
  · exact ⟨fun eq => (built_iff small).mp (Option.some.inj eq),
      fun hit => congrArg some ((built_iff small).mpr hit)⟩

def search (ops : Ops S) (p : Program) (s : Text) (i : ObjectId) (n : Number) (h : Heap S) :=
  let r := p.find s n
  if RegExpUnicode.forward r then publish ops p s i r h else none

def Searched (ops : Ops S) (p : Program) (s : Text) (i : ObjectId) (n : Number) (h : Heap S)
    (out : Outcome S AnswerId) :=
  ∃ r, p.Found s n r ∧ RegExpUnicode.forward r = true ∧ Published ops p s i r h out

theorem search_iff (small : p.names.length < Arrays.maxLength) :
    search ops p s i n h = some out ↔ Searched ops p s i n h out := by
  dsimp only [search]
  constructor
  · split
    next ok => exact fun hit => ⟨_,find_iff.mp rfl,ok,(publish_iff small).mp hit⟩
    next => intro no;cases no
  · rintro ⟨r,selected,ordered,done⟩
    rw [find_iff.mpr selected,ite_eq_left ordered]
    exact (publish_iff small).mpr done

def run (ops : Ops S) (p : Program) (h : Heap S) (i : ObjectId) (s : Text) :=
  if RegExpUnicode.allowed p.code s then
    after (get ops.getter h i lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) (search ops p s i)
  else none

def Executed (ops : Ops S) (p : Program) (h : Heap S) (i : ObjectId) (s : Text) :=
  fun out => RegExpUnicode.allowed p.code s = true ∧
    Follows (Get ops.getter h i lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        (Searched ops p s i)) out

theorem run_iff : run ops p h i s = some out ↔ Executed ops p h i s out := by
  rw [run,Executed]
  split
  next ok =>
    have small : p.names.length < Arrays.maxLength :=
      (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).2.1
    rw [and_iff_right ok]
    exact Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => search_iff small
  next no =>
    constructor
    · intro eq;cases eq
    · exact fun hit => False.elim (no hit.1)

theorem unique (a : Executed ops p h i s x) (b : Executed ops p h i s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Objects.RegExpNames

