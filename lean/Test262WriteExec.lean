import Test262WritePattern
import Test262WriteObserve

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write

/-!
Var names are already instantiated when initializers run in source order.
A trailing let is present during the entire assignment in its TDZ.
A for-of uses the actual iterator yielded by the outer array or string.
The fixed bound for nested patterns is independent of iteration count.
-/

def iteration (strict helpers : Bool) (p : Program) (value : Value) : Action Unit := do
  pattern strict p.target value
  commands (observe helpers) p.body

def repeatFor (perform : Value → Action Unit) : List Value → Action Unit
  | [] => do
    let .none ← step true (.array []) | unsupported
    pure ()
  | v :: vs => do
    let some (item, next) ← step true (.array (v :: vs)) | unsupported
    protect next (perform item) (repeatFor perform vs)

def forEach (strict helpers : Bool) (p : Program) : Action Unit := do
  let arg ← expression "" p.argument
  let .array xs ← acquire arg | unsupported
  repeatFor (iteration strict helpers p) xs

def evaluate (strict helpers : Bool) (p : Program) : Action Unit := do
  match p.statement with
  | .assign none =>
    let _ ← assign strict p.target p.argument
  | .assign (some x) =>
    let dest ← resolve strict x
    put (← assign strict p.target p.argument) dest
  | .forOf => forEach strict helpers p

def statementBody (strict helpers : Bool) (p : Program) : Action Unit := do
  evaluate strict helpers p
  commands (observe helpers) p.following

def attempt (strict helpers : Bool) (p : Program) : Action Unit :=
  match p.expected with
  | none => statementBody strict helpers p
  | some e => observeFailure e (statementBody strict helpers p)

def run (strict helpers : Bool) (p : Program) : Action Unit := do
  require (!(strict && p.sloppyOnly))
  commands declaration p.setup
  attempt strict helpers p
  commands (observe helpers) p.after
  finish p.pending

def Program.check (p : Program) (strict helpers : Bool) : Bool :=
  match (run strict helpers p).run (begin p) with
  | some (.ok (),_) => true
  | _ => false

def Program.all (p : Program) (modes : Modes) (helpers : Bool) : Bool :=
  match modes with
  | .both => p.check false helpers && p.check true helpers
  | .strict => p.check true helpers
  | .sloppy => p.check false helpers

theorem all_iff {p : Program} {modes helpers} : p.all modes helpers = true ↔
    ∀ strict, modes.includes strict = true → p.check strict helpers = true := by
  cases modes with
  | both =>
    rw [Program.all, Bool.and_eq_true]
    constructor
    · intro h b _
      cases b
      · exact h.1
      · exact h.2
    · exact fun h => ⟨h false rfl,h true rfl⟩
  | strict =>
    constructor
    · intro h b hb
      cases b
      · cases hb
      · exact h
    · exact fun h => h true rfl
  | sloppy =>
    constructor
    · intro h b hb
      cases b
      · exact h
      · cases hb
    · exact fun h => h false rfl

theorem for_exhausted (perform : Value → Action Unit) (s : State) :
    (repeatFor perform []).run s = some (.ok (), s.push (.step true)) := rfl

theorem for_next {perform : Value → Action Unit} {s v u}
    (h : (perform v).run (s.push (.step true)) = some (.ok (),u)) (vs : List Value) :
    (repeatFor perform (v :: vs)).run s = (repeatFor perform vs).run u := by
  change (protect (.array vs) (perform v) (repeatFor perform vs)).run (s.push (.step true)) = _
  simp only [protect,h]

theorem for_abrupt {perform : Value → Action Unit} {s v u e}
    (h : (perform v).run (s.push (.step true)) = some (.error e,u)) (vs : List Value) :
    (repeatFor perform (v :: vs)).run s = some (.error e,u.push .close) := by
  change (protect (.array vs) (perform v) (repeatFor perform vs)).run (s.push (.step true)) = _
  simp only [protect,h]
  rfl

end JsProof.Test262.Destructuring.Write
