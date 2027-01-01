import FlowClassLiteralBinding

/-! Getter and setter bodies resolve the result using their formal
    argument before assigning the optional destination. A failed
    callback produces the model's TypeError completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.ObjectLiteral.LiteralFlow
open Values (Datum Text)
open Objects
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def body (b : Body) (actual : V) : Code V :=
  (ref b.argument actual b.result).bind fun v =>
  (match b.destination with
    | none => (.done () : Code Unit)
    | some x => save x v).bind fun _ =>
  .done (if b.returns then v else .undef)

theorem body_effect (b actual h) :
    effect (body b actual) h = b.eval h actual := by
  have seen := ref_effect b.argument actual b.result h
  unfold Reads at seen
  rw [body,sequence,seen,Body.eval]
  cases b.result.eval h b.argument actual with
  | none => rfl
  | some v =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    cases b.destination with
    | none => rfl
    | some x =>
      dsimp only
      rw [sequence,saved]
      cases bind h x v <;> rfl

def resolveBody (f : ObjectId) (args : List V) : Code V :=
  .read fun h => fetch (callback h f) fun b => body b (args.head?.getD .undef)

theorem resolved (f args h) :
    effect (resolveBody f args) h = (callback h f).bind (Body.eval h (args.head?.getD .undef)) := by
  rw [resolveBody,effect]
  cases callback h f with
  | none => rfl
  | some b => exact body_effect b _ h

def fire (f : ObjectId) (_receiver : V) (args : List V) : Code Answer :=
  Flow.Linear.onBlocked ((resolveBody f args).bind fun v => .done (.normal v)) (.done .typeError)

theorem fire_effect (f receiver args h) :
    effect (fire f receiver args) h = some (invoke f receiver args h) := by
  rw [fire,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,sequence,resolved]
  unfold invoke
  cases (callback h f).bind (Body.eval h (args.head?.getD .undef)) with
  | none => rfl
  | some pair => cases pair; rfl

theorem dispatch : Flow.OrdinaryAccess.Dispatches machine fire invoke := by
  intro fn recv args h r t
  rw [Flow.Linear.runs_iff,fire_effect]

def receiverOf (x : String) : Code ObjectId :=
  (readName x).bind fun
    | .object i => .read fun h =>
      insist (h.extra.literals.contains i || h.extra.descriptors.contains i) (.done i)
    | _ => .blocked "missing object receiver"

theorem receiver_effect (x h) : Reads h (receiverOf x) (receiver h x) := by
  have seen := read_effect x h
  unfold Reads at seen ⊢
  rw [receiverOf,sequence,seen,receiver]
  cases lookup h x with
  | none => rfl
  | some v =>
    cases v with
    | object i =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
      cases h.extra.literals.contains i || h.extra.descriptors.contains i <;> rfl
    | _ => rfl

end JsProof.Test262.ObjectLiteral.LiteralFlow
