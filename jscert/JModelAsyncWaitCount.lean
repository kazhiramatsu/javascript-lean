import JModelAsyncWaitWake
import JModelAtomicGate

/-!
Carry the count conversion log to the notification. In the masked
case the symbol lookup must miss, and OrdinaryToPrimitive runs with
number hint before the resulting string is converted to a count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitCount
open Test262 Test262.AtomicNotify
open Flow.Linear (Code machine fetch effect)
open AsyncWaitInput (fetch_iff)
variable {W : Type} {s t : W} {c : Count} {a : Argument} {log : List Event}

def checked := AtomicGate.check .notify input.target index

theorem location : Flow.Runs machine checked () (.ok ⟨input.fixed.record,0,0⟩) () :=
  AsyncMachine.relation.mp (AtomicGate.check_iff.mpr validated.2)

def primitive : Code W (Values.Text × List Event) :=
  fetch (AtomicNotify.inspect realm 1 symbol) fun
    | (.normal (.primitive .undef),h) =>
      fetch (Objects.Conversion.ordinary ops h 1 .number) fun
        | (.normal (.primitive (.text text)),u) => .done (text,u.extra)
        | _ => .blocked "ordinary conversion did not yield text"
    | _ => .blocked "unexpected primitive hook"

theorem primitive_eq (s : W) : effect primitive s = some ((label,history),s) := rfl

def number (text : Values.Text) (events : List Event) : Code W (Count × List Event) :=
  fetch (NumericText.toNumber text) fun n => .done (normalize n,events)

def argument : Argument → Code W (Count × List Event)
  | .missing | .undefined => .done (.unlimited,[])
  | .infinity => .done (normalize .posInfinity,[])
  | .negative => .done (normalize (.ofInt (-3)),[])
  | .nan => .done (normalize .nan,[])
  | .digits => number (GeneratorMeta.ascii "33") []
  | .masked => primitive.bind fun (text,events) => number text events

theorem conversion (a : Argument) (s : W) :
    effect (argument a) s = (convert a).map fun pair => (pair,s) := by
  cases a with
  | masked =>
    rw [argument,Flow.Linear.sequence,primitive_eq,convert,called.2.2]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [number]
    cases NumericText.toNumber label <;> rfl
  | digits =>
    rw [argument,number,convert]
    cases NumericText.toNumber (GeneratorMeta.ascii "33") <;> rfl
  | _ => rfl

theorem argument_iff :
    Flow.Runs machine (argument a) s (c,log) t ↔ convert a = some (c,log) ∧ s = t := by
  rw [Flow.Linear.runs_iff,conversion]
  obtain ⟨_,_,ok⟩ := convert_total a
  rw [ok,Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq]

theorem fallback_log (h : Flow.Runs machine (argument .masked) s (c,log) t) :
    c = .finite 0 ∧ log = history ∧ s = t := by
  obtain ⟨ev,eq⟩ := argument_iff.mp h
  cases Option.some.inj (fallback.2.symm.trans ev)
  exact ⟨rfl,rfl,eq⟩

end JsProof.JSCert.Registered.AsyncWaitCount
