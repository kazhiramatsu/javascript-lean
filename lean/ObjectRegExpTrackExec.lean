import ObjectRegExpTrackSearch
import ObjectRegExpNamedDispatch

/-! Non-stateful, case-sensitive RegExpBuiltinExec. The optional
indices phase receives exactly the spans underlying the ordinary
captures. Read and convert lastIndex before searching. There is no
write-back on either outcome. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTracks
open Values (Text Number)
open Outcome (after Follows)
open RegExpNames (Names build Built)
open RegExpUnit (Ops)
open RegExpCore (AnswerId)
open RegExpExec (lastKey)

def Term.layout (p : Term) : RegExpNames.Program := ⟨.empty,p.names,false,false⟩

def once (y : State) (ns : Names) : Names → Bool
  | [] => true
  | none :: rest => once y ns rest
  | some k :: rest => decide ((candidates y ns k).length ≤ 1) && once y ns rest

theorem once_iff :
    once x ns ks = true ↔ ∀ k, some k ∈ ks → (candidates x ns k).length ≤ 1 := by
  induction ks with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons k ks ih =>
    cases k with
    | none =>
      rw [once,ih]
      constructor
      · intro ok name mem
        cases mem with
        | tail _ m => exact ok name m
      · exact fun ok name m => ok name (.tail _ m)
    | some v =>
      rw [once,Bool.and_eq_true_iff,decide_eq_true_iff,ih]
      constructor
      · intro ok name mem
        cases mem with
        | head => exact ok.1
        | tail _ m => exact ok.2 name m
      · exact fun ok => ⟨ok _ (.head _),fun name m => ok name (.tail _ m)⟩

abbrev Extend (S : Type) :=
  ObjectId → Text → Names → Hit → ObjectId → Heap S → Option (Heap S)

def plain : Extend S := fun _ _ _ _ _ t => some t

variable {S : Type} (extend : Extend S) {ops : Ops S} {p : Term} {s : Text} {h : Heap S}
  {i : ObjectId}

def publish (ops : Ops S) (p : Term) (s : Text) (_n : Number) (h : Heap S) :
    Option (Outcome S AnswerId) := do
  let result ← find s p
  match result with
  | none => return (.normal none,h)
  | some a =>
    if once a.stop p.names p.names then
      let (.normal (some arrayId),u) ← some (build ops.arrayPrototype s p.names (some (a.view s)) h)
        | none
      let t ← extend ops.arrayPrototype s p.names a arrayId u
      return (.normal (some arrayId),t)
    else none

inductive Published (ops : Ops S) (p : Term) (s : Text) (_n : Number) (h : Heap S) :
    Outcome S AnswerId → Prop where
  | miss : Selected s p none → Published ops p s _n h (.normal none,h)
  | hit : Selected s p (some a) →
      (∀ k, some k ∈ p.names → (candidates a.stop p.names k).length ≤ 1) →
      Built ops.arrayPrototype s p.names h (some (a.view s)) (.normal (some arrayId),u) →
      extend ops.arrayPrototype s p.names a arrayId u = some t →
      Published ops p s _n h (.normal (some arrayId),t)

theorem publish_iff (small : p.names.length < Arrays.maxLength) :
    publish extend ops p s v h = some out ↔ Published extend ops p s v h out := by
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

def supported (p : Term) (s : Text) :=
  p.checked p.names && RegExpUnicode.allowed p.layout.code s

def run (ops : Ops S) (p : Term) (h : Heap S) (i : ObjectId) (s : Text) :=
  if supported p s then
    after (get ops.getter h i lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) (publish extend ops p s)
  else none

def Executed (ops : Ops S) (p : Term) (h : Heap S) (i : ObjectId) (s : Text) :=
  fun out => supported p s = true ∧
    Follows (Get ops.getter h i lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        (Published extend ops p s)) out

theorem run_iff : run extend ops p h i s = some out ↔ Executed extend ops p h i s out := by
  rw [run,Executed]
  split
  next ok =>
    have allowed := (Bool.and_eq_true_iff.mp ok).2
    have small : p.names.length < Arrays.maxLength :=
      (of_decide_eq_true (Bool.and_eq_true_iff.mp allowed).2).2.1
    rw [and_iff_right ok]
    exact Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => publish_iff extend small
  next no =>
    constructor
    · intro eq;cases eq
    · exact fun hit => False.elim (no hit.1)

theorem deterministic (a : Executed extend ops p h i s x) (b : Executed extend ops p h i s y) :
    x = y := Option.some.inj (((run_iff extend).mpr a).symm.trans ((run_iff extend).mpr b))

end JsProof.Objects.RegExpTracks
