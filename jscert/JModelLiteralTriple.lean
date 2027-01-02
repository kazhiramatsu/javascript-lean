import JModelLiteralNames

/-!
The three argument comparisons use the allocated identities. The VM
retains the method receiver and all input slots across a possible
suspension. Each reported pair compares an actual write with the
object selected by its own source index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear
open Objects (ObjectId)

def beforeCall (c : ObjectId) (h : Store) :=
  let h := save (save (save (save h "value3" (.object c)) "arg1" .undef)
    "arg2" .undef) "arg3" .undef
  h.allocate LiteralMethod.fresh

def answers (a b c x y z : Nat) (u : Store) : Option Report := do
  pure (result u [.same (← read u "arg1") (← actual a b c x),
    .same (← read u "arg2") (← actual a b c y),.same (← read u "arg3") (← actual a b c z)])

def answer (a b c x y z : Nat) : Task Report :=
  .read fun u => fetch (answers a b c x y z u) .done

theorem answer_eq (a b c x y z : Nat) (u : Store) :
    effect (answer a b c x y z) u = (answers a b c x y z u).map packed := by
  rw [answer,effect,Flow.Linear.lookup]
  cases seen : answers a b c x y z u with
  | none => rfl
  | some r =>
    unfold answers at seen
    iterate 6 obtain ⟨_,_,seen⟩ := GeneratorMeta.unpack seen
    cases seen
    rfl

def sendTriple (a b c home : Nat) (strict gen : Bool) (x y z : Nat) : Task Report :=
  (install home (kind gen) "method" strict 3 .assign).bind fun f =>
  (saveAs "obj" (.object home)).bind fun _ => .read fun t =>
  fetch (read t "value1") fun v1 =>
  fetch (read t "value2") fun v2 =>
  fetch (read t "value3") fun v3 =>
    (call f (.explicit home) [v1,v2,v3] gen).bind fun _ => answer a b c x y z


def expectedTriple (a b c home : Nat) (strict gen : Bool) (x y z : Nat) (h : Store) :
    Option Report := do
  let (f,t) ← once h home (kind gen) "method" strict 3 .assign
  let t := save t "obj" (.object home)
  let args := [← read t "value1",← read t "value2",← read t "value3"]
  let (_,u) ← LiteralMethod.call t f (.explicit home) args gen
  answers a b c x y z u

theorem send_eq (a b c home : Nat) (strict gen : Bool) (x y z : Nat) (h : Store) :
    effect (sendTriple a b c home strict gen x y z) h =
      (expectedTriple a b c home strict gen x y z h).map packed := by
  rw [sendTriple,sequence,install_eq,expectedTriple]
  cases once h home (kind gen) "method" strict 3 .assign with
  | none => rfl
  | some made =>
    obtain ⟨f,t⟩ := made
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,saveAs,emit_effect,Option.bind_eq_bind,Option.bind_some,effect,Flow.Linear.lookup]
    let u := save t "obj" (.object home)
    cases read u "value1" with
    | none => rfl
    | some v1 =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.lookup]
      cases read u "value2" with
      | none => rfl
      | some v2 =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.lookup]
        cases read u "value3" with
        | none => rfl
        | some v3 =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [sequence,call_eq]
          cases LiteralMethod.call u f (.explicit home) [v1,v2,v3] gen with
          | none => rfl
          | some result => cases result; exact answer_eq _ _ _ _ _ _ _

def triple (strict gen : Bool) (x y z : Nat) : Task Report :=
  fresh.bind fun a => (saveAs "value1" (.object a)).bind fun _ =>
  fresh.bind fun b => (saveAs "value2" (.object b)).bind fun _ =>
  fresh.bind fun c => (emit (beforeCall c)).bind fun home =>
    sendTriple a b c home strict gen x y z

theorem triple_eq (strict gen : Bool) (x y z : Nat) :
    effect (triple strict gen x y z) initial =
      (LiteralMethod.parameters strict gen x y z).map packed := by
  let a := initial.allocate LiteralMethod.fresh
  let b := (save a.2 "value1" (.object a.1)).allocate LiteralMethod.fresh
  let c := (save b.2 "value2" (.object b.1)).allocate LiteralMethod.fresh
  let home := beforeCall c.1 c.2
  exact send_eq a.1 b.1 c.1 home.1 strict gen x y z home.2

end JsProof.JSCert.Registered.LiteralPlan
