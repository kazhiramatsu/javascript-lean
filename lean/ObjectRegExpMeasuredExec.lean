import ObjectRegExpMeasuredIndices

/-! One selected hit feeds both the capture array and its optional
indices dictionary. The existing RegExpTracks once check rejects any
ambiguous participating name before the result can be published.
No global or sticky flags are supported by this entry point. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

namespace JsProof.Objects.RegExpMeasured
open Values (Text)
open RegExpIndices (Span)
open RegExpNames (Names)
open RegExpTracks (State Matcher Continuation Reply Forward Hit portion)

open Values (Number)
open Outcome (after Follows)
open RegExpNames (build Built)
open RegExpUnit (Ops)
open RegExpCore (AnswerId)
open RegExpExec (lastKey)
open RegExpTracks (once once_iff candidates)

variable {S : Type} {ops : Ops S} {p : Rule} {s : Text} {h : Heap S}
  {i : ObjectId}

def publish (ops : Ops S) (p : Rule) (s : Text) (_n : Number) (h : Heap S) :
    Option (Outcome S AnswerId) := do
  let result ← find s p
  match result with
  | none => return (.normal none,h)
  | some a =>
    if once a.stop p.names p.names then
      let (.normal (some arrayId),u) ← some (build ops.arrayPrototype s p.names (some (a.view s)) h)
        | none
      let t ← extend p.indices ops.arrayPrototype s p.names a arrayId u
      return (.normal (some arrayId),t)
    else none

inductive Published (ops : Ops S) (p : Rule) (s : Text) (_n : Number) (h : Heap S) :
    Outcome S AnswerId → Prop where
  | miss : Selected s p none → Published ops p s _n h (.normal none,h)
  | hit : Selected s p (some a) →
      (∀ k, some k ∈ p.names → (candidates a.stop p.names k).length ≤ 1) →
      Built ops.arrayPrototype s p.names h (some (a.view s)) (.normal (some arrayId),u) →
      extend p.indices ops.arrayPrototype s p.names a arrayId u = some t →
      Published ops p s _n h (.normal (some arrayId),t)

theorem publish_iff (small : p.names.length < Arrays.maxLength) :
    publish ops p s v h = some out ↔ Published ops p s v h out := by
  constructor
  · intro ok
    unfold publish at ok
    obtain ⟨result,selected,more⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | none => cases more;exact .miss (find_iff.mp selected)
    | some a =>
      dsimp only at more
      split at more
      next yes =>
        obtain ⟨⟨reply,u⟩,built,final⟩ := Assign.bind_some_iff.mp more
        cases reply with
        | typeError | throwValue => cases final
        | normal answer =>
          cases answer with
          | none => cases final
          | some arrayId =>
            obtain ⟨_,added,done⟩ := Assign.bind_some_iff.mp final
            cases done
            exact .hit (find_iff.mp selected) (once_iff.mp yes)
              ((RegExpNames.built_iff small).mp (Option.some.inj built)) added
      next => cases more
  · intro ok
    cases ok with
    | miss sel => rw [publish,find_iff.mpr sel];rfl
    | hit sel once built added =>
      rw [publish,find_iff.mpr sel]
      dsimp only [Bind.bind,Option.bind]
      rw [ite_eq_left (once_iff.mpr once),(RegExpNames.built_iff small).mpr built]
      dsimp only
      rw [added];rfl

def supported (p : Rule) (s : Text) :=
  p.body.checked && RegExpUnicode.allowed p.layout.code s

def run (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text) :=
  if supported p s then
    after (get ops.getter h i lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) (publish ops p s)
  else none

def Executed (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text) :=
  fun out => supported p s = true ∧
    Follows (Get ops.getter h i lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        (Published ops p s)) out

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

theorem deterministic (a : Executed ops p h i s x) (b : Executed ops p h i s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem materialized (ok : Published ops p s v h (.normal (some i),t)) :
    ∃ a u, Selected s p (some a) ∧ Captures s a 1 p.names.length (slots a.stop 1 p.names.length) ∧
      (∀ k, some k ∈ p.names → (candidates a.stop p.names k).length ≤ 1) ∧
      Built ops.arrayPrototype s p.names h (some (a.view s)) (.normal (some i),u) ∧
      Extended ops.arrayPrototype s p.names a i u p.indices t := by
  cases ok with
  | hit yes once made done => exact ⟨_,_,yes,yes.captures _ _,once,made,extended done⟩

end JsProof.Objects.RegExpMeasured
