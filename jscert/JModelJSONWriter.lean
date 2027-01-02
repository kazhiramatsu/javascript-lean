import JModelJSONWriteParts

/-!
Handle raw text, primitives, omitted values, and containers after
property preparation. Fuel zero blocks the machine. A normal omitted
value has a reachable final state even though no text is returned.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONWriter
open Objects
open JSONWrite (Ops Settings Prepared)
open JSONEffect (lift lifted followed chain)
open Values (Text)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)

variable {S : Type} (ops : Ops S)

def emit (writer : JSONWriteParts.Writer S) (frame : JSONWrite.Frame) :
    Prepared → JSONEffect.Op S (Option Text)
  | .raw text => lift fun h => JSONWrite.token h text
  | .value (.primitive d) => lift fun h => JSONWrite.atom ops h d
  | .value (.symbol _) => .done (.normal none)
  | .value (.object i) =>
    if ops.callable i then .done (.normal none)
    else JSONEffect.proceed (lift fun h => ops.isArray h i)
      (JSONWriteParts.container ops writer frame i)

def write : Nat → JSONWriteParts.Writer S
  | 0,_,_,_ => .blocked "JSON write depth"
  | fuel+1,frame,i,k =>
    JSONEffect.proceed (JSONWritePrepare.prepare ops frame.settings.filter i k)
      (emit ops (write fuel) frame)

def start (n : Nat) (cfg : Settings) (proto : ObjectId) (v : Objects.Value) :
    JSONEffect.Op S (Option Text) :=
  let holder : Code (Heap S) ObjectId :=
    .action (fun h => some (h.allocate (Reviver.root proto v))) "wrapper"
  holder.bind fun i => write ops n {settings := cfg} i []

theorem emission {writer visit} (ok : JSONWriteParts.Models writer visit) (frame x h) :
    effect (emit ops writer frame x) h = JSONWrite.emit ops visit frame x h := by
  cases x with
  | raw => exact lifted _ _
  | value v =>
    cases v with
    | primitive => exact lifted _ _
    | symbol => rfl
    | object i =>
      rw [emit,JSONWrite.emit]
      cases ops.callable i
      · change effect (JSONEffect.proceed _ _) _ = _
        rw [followed,lifted]
        exact chain rfl fun _ _ => JSONWriteParts.container_eq ops _ _ _ _ ok
      · rfl

theorem walk (n : Nat) : JSONWriteParts.Models (write ops n) (JSONWrite.run ops n) := by
  induction n with
  | zero => exact fun _ _ _ _ => rfl
  | succ n ih =>
    intro frame h i k
    rw [write,followed,JSONWritePrepare.prepared,JSONWrite.run]
    exact chain rfl fun _ _ => emission ops ih _ _ _

theorem start_eq (n cfg proto h v) :
    effect (start ops n cfg proto v) h = JSONWrite.start ops n cfg proto h v := by
  unfold start
  rw [Flow.Linear.sequence,Flow.Linear.action]
  exact walk ops n _ _ _ _

variable {ops} {n : Nat} {cfg : Settings} {proto : ObjectId} {h : Heap S} {v : Objects.Value}
  {out : Outcome S (Option Text)}

theorem written : JSONEffect.Emit (start ops n cfg proto v) h out ↔
    JSONWrite.Starts ops n cfg proto h v out := by
  rw [JSONEffect.emitted,start_eq,JSONWrite.start_iff]

theorem supported {frame i k} : JSONEffect.Emit (write ops n frame i k) h out ↔
    JSONWrite.Trace ops n frame h i k out := by
  rw [JSONEffect.emitted,walk,JSONWrite.run_iff]

theorem positive (ok : JSONEffect.Emit (start ops n cfg proto v) h out) : 0 < n := by
  cases n with
  | zero =>
    rw [JSONEffect.emitted,start_eq] at ok
    cases ok
  | succ => exact Nat.zero_lt_succ _

theorem omitted (ops : Ops S) (frame : JSONWrite.Frame) (n : Nat) (i : Objects.SymbolId) (h : Heap S) :
    Ends (emit ops (write ops n) frame (.value (.symbol i))) h (.normal none) h :=
  AsyncMachine.relation.mpr .done

end JsProof.JSCert.Registered.JSONWriter
