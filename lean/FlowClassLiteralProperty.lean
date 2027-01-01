import FlowClassLiteralWrite

/-! Ordinary data and accessor definitions share the same descriptor
    application. A direct __proto__ initializer instead walks the
    prototype chain, leaving the object unchanged for other primitives. -/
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

def putField (i : ObjectId) (k : Text) (d : Delta) : Code Unit :=
  .read fun h => fetch (h.node i) fun o =>
    fetch (Objects.Properties.define o (.string k) d.fields) fun n =>
    .write (h.setNode i n) (.done ())

theorem field_effect (i k d h) :
    effect (putField i k d) h = (put h i k d).map receipt := by
  rw [putField,effect,put]
  apply found
  intro o
  apply found
  exact fun _ => rfl

def connect (i : ObjectId) (p : Option ObjectId) : Code Unit :=
  (Flow.PrototypeGraph.set i p).bind fun
    | .normal true => .done ()
    | _ => .blocked "cannot link prototype"

theorem connect_effect (i p h) :
    effect (connect i p) h = (link h i p).map receipt := by
  rw [connect,sequence,effect_of_implements (Flow.PrototypeGraph.set_iff ..),link]
  cases Prototypes.set h i p with
  | none => rfl
  | some pair => rcases pair with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

def change (i : ObjectId) : V → Code Unit
  | .primitive .null => connect i none
  | .object j => .read fun h =>
    insist (h.extra.literals.contains j || h.extra.anonymous.contains j) (connect i (some j))
  | _ => .done ()

theorem change_effect (i v h) :
    effect (change i v) h = (prototype h i v).map receipt := by
  cases v with
  | primitive d =>
    cases d with
    | null => exact connect_effect i none h
    | _ => rfl
  | object j =>
    rw [change,effect,prototype]
    apply allow
    exact fun _ => connect_effect i (some j) h
  | symbol => rfl

def create (direct : Bool) : Source → Code V
  | .ref r => ref none .undef r
  | .anonymous => emit fun h => anonymous h direct
  | .symbol _ => emit fun h =>
    (.symbol h.extra.symbolCount,{h with extra.symbolCount := h.extra.symbolCount+1})
  | .object => (emit fresh).bind fun i => .done (.object i)

theorem create_effect (direct src h) :
    effect (create direct src) h = src.create h direct := by
  cases src with
  | ref r =>
    have seen := ref_effect none .undef r h
    unfold Reads at seen
    rw [create,seen,Source.create]
    cases r.eval h none .undef <;> rfl
  | _ => rfl

def install (i : ObjectId) : Entry → Code Unit
  | .shorthand x => (readName x).bind fun v => putField i (unitCodes x) (.data v)
  | .accessor k b =>
    (emit fun h => newCallback h b).bind fun f => putField i k (b.delta f)
  | .data c k src =>
    let direct := (Entry.data c k src).prototype
    (create direct src).bind fun v =>
      if direct then change i v else putField i k (.data v)

theorem install_effect (i e h) :
    effect (install i e) h = (e.run h i).map receipt := by
  cases e with
  | shorthand x =>
    rw [install,Entry.run]
    apply after (read_effect x h)
    exact fun v => field_effect _ _ (.data v) h
  | accessor k b =>
    rw [install,Entry.run,sequence,Flow.Linear.emit_effect]
    exact field_effect i k _ _
  | data c k src =>
    rw [install,Entry.run]
    apply value (create_effect (Entry.data c k src).prototype src h)
    intro v t
    cases (Entry.data c k src).prototype with
    | false => exact field_effect i k (.data v) t
    | true => exact change_effect i v t

end JsProof.Test262.ObjectLiteral.LiteralFlow
