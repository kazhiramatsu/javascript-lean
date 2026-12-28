import Test262LexicalUpdateInc
import Test262ClassicForCost

/-!
A classic const head has no per-iteration binding to copy. The test reads the initialized cell. A false guard bypasses the postfix operator. A true guard reaches the invalid assignment after exactly one empty body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalUpdate
open LexicalInit (Site Store Chain access bind reserve install)
open ForOf.Lexical (num)
open Values (Number)
open ClassicFor (Execution Loop)

/-- A missing store is an unsupported state. It is never an accepted
completion and never turns into a JavaScript exception. -/
def test (strict : Bool) (env : Chain) (limit : Nat) : ClassicFor.Action (Option Store) Objects.Value :=
  fun state =>
    match state.bind (access strict env .read) with
    | some (.ok (.primitive (.number n)),t) =>
      (.ok (.primitive (.flag (n.lt (.ofNat limit)))),some t)
    | _ => (.ok .undef,none)

def increment (strict : Bool) (env : Chain) : ClassicFor.Action (Option Store) Unit :=
  fun state =>
    match state.bind (post strict env) with
    | some (.error (.immutable _),t) => (.error .typeError,some t)
    | some (.ok _,t) => (.ok (),some t)
    | _ => (.ok (),none)

def machine (strict : Bool) (i : Site) (parent : Chain) (initial limit : Nat) :
    Loop (Option Store) :=
  ⟨fun s => (.ok (),s.bind (fun t => install i (num initial) (reserve i true t))),
    ClassicFor.skip,test strict (bind i true parent) limit,
    fun s => (.normal none,s),increment strict (bind i true parent)⟩

def inside (initial limit : Nat) := (Number.ofNat initial).lt (.ofNat limit)

theorem guard_value {initial limit : Nat} (a : initial ≤ 2^53) (b : limit ≤ 2^53) :
    inside initial limit = decide (initial < limit) :=
  Number.natural_lt a b

theorem prepared (strict i parent initial limit s) :
    ClassicFor.Begin (machine strict i parent initial limit) (some s)
      (.more .undef (some (active i true (num initial) s))) := by
  refine .ready ?_ rfl
  exact congrArg (fun x => (Except.ok (),x))
    (LexicalInit.once i true (num initial) .undef s).1

theorem guarded (strict i parent initial limit s) :
    let t := active i true (num initial) s
    (machine strict i parent initial limit).test (some t) =
      (.ok (.primitive (.flag (inside initial limit))),some t) := by
  have read := LexicalInit.ready (env := bind i true parent) (i := i) rfl
    (LexicalInit.own i true (num initial) (reserve i true s)) strict
  unfold machine test
  dsimp only [active,Option.bind]
  rw [read]
  rfl

theorem classic (strict i parent s) {initial limit : Nat}
    (yes : inside initial limit = true) (ok : Computes (num initial)) :
    Execution (machine strict i parent initial limit) [] 1 (some s)
      ⟨.increment,.raised .typeError,some (active i true (num initial) s)⟩ := by
  let t := active i true (num initial) s
  have guardHit := guarded strict i parent initial limit s
  rw [yes] at guardHit
  have bad := (immutable i parent s strict (num initial)).mpr ok
  refine ⟨_,prepared strict i parent initial limit s, .next
    (.change (e := .normal none) (u := some t) (w := some t) guardHit rfl rfl rfl rfl ?_) .done⟩
  unfold machine increment
  dsimp only [Option.bind,t]
  rw [bad]

theorem skipped (strict i parent s) {initial limit : Nat}
    (no : inside initial limit = false) :
    Execution (machine strict i parent initial limit) [] 1 (some s)
      ⟨.test,.normal (some .undef),some (active i true (num initial) s)⟩ := by
  have first := guarded strict i parent initial limit s
  rw [no] at first
  exact ⟨_,prepared strict i parent initial limit s,.next (.no first rfl) .done⟩

end JsProof.Test262.LexicalUpdate
