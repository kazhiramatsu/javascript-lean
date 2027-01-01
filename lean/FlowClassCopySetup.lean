import FlowClassCopyBuild

/-! Complete setup, including source objects and symbol allocation.
    Evaluate a computed key before the descriptor value and re-read
    the object only after both expressions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CopyScripts.CopyFlow
open Values (Text Number)
open Objects (Key ObjectId Descriptor Object)
open Flow (Runs)
open Flow.Linear (effect machine expansion sequence runs_iff effect_of_implements)

variable {h t : Realm} {i : ObjectId}

def key (name : Name) : Command Key := .action (fun h => name.eval h) "missing name"

def descriptor (p : Property) : Command Descriptor :=
  match p.member with
  | .data x =>
    (input x).bind fun v => .done (.data v p.writable p.enumerable p.configurable)
  | .accessor fn =>
    (closure fn).bind fun id => .done (.accessor (some id) none p.enumerable p.configurable)

theorem descriptor_effect (s p) :
    effect (descriptor p) s = Property.eval s p := by
  unfold descriptor Property.eval
  cases p.member with
  | data x =>
    rw [sequence,input,Flow.Linear.action]
    dsimp only
    cases x.eval s <;> rfl
  | accessor g =>
    rw [sequence,closure,Flow.Linear.emit_effect]
    rfl

def add (id : ObjectId) (name : Name) (p : Property) : Command Unit :=
  (key name).bind fun k =>
  (descriptor p).bind fun d =>
  .read fun s =>
    Flow.Linear.fetch (s.node id) fun o =>
      Flow.Linear.insist (o.extensible && (o.own k).isNone)
        (.write (s.setNode id (o.put k d)) (.done ()))

def setup : Setup → Command Unit
  | .flag b => .read fun h =>
    Flow.Linear.insist h.extra.flag.isNone
      (.write (modify h fun l => {l with flag := some b}) (.done ()))
  | .count n => .read fun h =>
    Flow.Linear.insist h.extra.count.isNone
      (.write (modify h fun l => {l with count := some n}) (.done ()))
  | .log => .read fun h =>
    Flow.Linear.insist h.extra.log.isNone
      (.write (modify h fun l => {l with log := some []}) (.done ()))
  | .symbol desc => .read fun h =>
    Flow.Linear.insist h.extra.symbol.isNone
      ((Flow.Linear.emit (fun s => fresh s desc)).bind fun id =>
        .read fun t => .write (modify t fun l => {l with symbol := some id}) (.done ()))
  | .record name items => .read fun h =>
    Flow.Linear.insist (h.lookup name).isNone
      ((literal items).bind fun id => .read fun t => .write (remember t name id) (.done ()))
  | .define name k p => .read fun h =>
    Flow.Linear.fetch (h.lookup name) fun id => add id k p
  | .store name lit => .read fun h =>
    Flow.Linear.fetch (h.lookup name) fun id =>
    Flow.Linear.fetch h.extra.symbol fun sym =>
      store id (.symbol sym) lit.eval

theorem setup_effect (arg : Setup) (s : Realm) :
    effect (setup arg) s = (arg.eval s).map unitAt := by
  cases arg with
  | flag => rw [setup,effect,Setup.eval]; cases s.extra.flag <;> rfl
  | count => rw [setup,effect,Setup.eval]; cases s.extra.count <;> rfl
  | log => rw [setup,effect,Setup.eval]; cases s.extra.log <;> rfl
  | symbol =>
    rw [setup,effect,Setup.eval]
    cases s.extra.symbol <;> rfl
  | record name items =>
    rw [setup,effect,Flow.Linear.test,Setup.eval]
    cases present : (s.lookup name).isNone with
    | false => rfl
    | true =>
      simp only [guard,ite_true,Option.bind_eq_bind]
      change effect ((literal items).bind fun id =>
        .read fun t => .write (remember t name id) (.done ())) s = _
      rw [sequence,literal_effect]
      cases CopyScripts.literal s items <;> rfl
  | define name k p =>
    rw [setup,effect,Flow.Linear.lookup,Setup.eval]
    cases s.lookup name with
    | none => rfl
    | some id =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [add,sequence,key,Flow.Linear.action]
      cases k.eval s with
      | none => rfl
      | some result =>
        rcases result with ⟨key,u⟩
        simp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,descriptor_effect]
        cases p.eval u with
        | none => rfl
        | some pair =>
          rcases pair with ⟨d,w⟩
          simp only [Option.bind_eq_bind,Option.bind_some,effect]
          rw [Flow.Linear.lookup]
          cases w.node id with
          | none => rfl
          | some o =>
            simp only [Option.bind_eq_bind,Option.bind_some]
            rw [Flow.Linear.test]
            cases o.extensible && (o.own key).isNone <;> rfl
  | store name lit =>
    rw [setup,effect,Flow.Linear.lookup,Setup.eval]
    cases s.lookup name with
    | none => rfl
    | some id =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [Flow.Linear.lookup]
      cases s.extra.symbol with
      | none => rfl
      | some sym => exact store_effect ..

def prepare := Flow.Series.compile setup

theorem prepare_effect (s env) :
    effect (prepare env) s = (CopyScripts.setup s env).map unitAt :=
  series (run := Setup.eval) setup_effect (fun _ => rfl) (fun _ _ _ => rfl) s env

theorem prepare_iff {env} : Runs machine (prepare env) h () t ↔ Prepared h env t :=
  (after_iff (prepare_effect ..)).trans (setup_iff ..)

end JsProof.Test262.CopyScripts.CopyFlow
