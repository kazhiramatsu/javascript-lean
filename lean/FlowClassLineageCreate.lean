import FlowClassLineageSearch

/-! Object.create converts its argument only after allocating the
    target. Literal descriptors are applied in own-key order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectLineage.LineageFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def properties : Source → Code PropertiesArg
  | .absent => .done (.raw .undef)
  | .empty x => (input x).bind fun v => .done (.raw v)
  | .data fs => .done (.data fs)

theorem properties_effect (src h) :
    effect (properties src) h = propertiesArg h src := by
  cases src with
  | empty x =>
    rw [properties,sequence,input_effect,propertiesArg]
    cases operand h x with
    | none => rfl
    | some pair => cases pair; rfl
  | _ => rfl

abbrev Table := List (Key × Properties.Fields)

def define (table : Table) (i : ObjectId) (k : Key) : Code Unit :=
  fetch (table.find? fun pair => decide (pair.1 = k)) fun pair =>
  .read fun h =>
  fetch (h.node i) fun o =>
  fetch (Properties.define o k pair.2) fun upd =>
  .write (h.setNode i upd) (.done ())

theorem define_effect (table i ks h) :
    effect (Flow.Series.compile (define table i) ks) h =
      (defineFields table h i ks).map receipt := by
  induction ks generalizing h with
  | nil => rfl
  | cons k ks ih =>
    rw [Flow.Series.compile,sequence,define,defineFields]
    cases table.find? (fun pair => decide (pair.1 = k)) with
    | none => rfl
    | some pair =>
      rcases pair with ⟨_,d⟩
      dsimp only [fetch,effect,Option.bind_eq_bind,Option.bind_some]
      cases h.node i with
      | none => rfl
      | some o =>
        dsimp only [fetch,Option.bind_some]
        cases Properties.define o k d with
        | none => rfl
        | some upd => exact ih _

def convert (i : ObjectId) (v : V) : Code Answer :=
  Flow.ObjectEffect.next (Flow.PrototypeGraph.coerce realm v) fun source =>
  .read fun h =>
  fetch (h.node source) fun o =>
  insist (!o.properties.any fun pair => pair.2.enumerable) <|
  .done (.normal (.object i))

theorem convert_effect (i v h) :
    effect (convert i v) h =
      (do
        let result ← Lineage.coerce realm h v
        result.bind fun source t => do
          let o ← t.node source
          guard (!o.properties.any fun pair => pair.2.enumerable)
          return (.normal (.object i),t)) := by
  rw [convert,Flow.ObjectEffect.next,sequence,Flow.PrototypeGraph.coerce_effect]
  cases Lineage.coerce realm h v with
  | none => rfl
  | some pair =>
    rcases pair with ⟨reply,t⟩
    cases reply with
    | normal source =>
      dsimp only [Flow.ObjectEffect.continueWith,Outcome.bind,effect,
        Option.bind_eq_bind,Option.bind_some]
      cases t.node source with
      | none => rfl
      | some o =>
        dsimp only [fetch,Option.bind_some]
        cases (!o.properties.any fun pair => pair.2.enumerable) <;> rfl
    | _ => rfl

def attach (i : ObjectId) : PropertiesArg → Code Answer
  | .raw (.primitive .undef) => .done (.normal (.object i))
  | .raw (.object _) => .blocked "expected primitive or literal descriptor bag"
  | .raw v => convert i v
  | .data table =>
    (data {} (table.map fun pair => (pair.1,.undef))).bind fun source =>
    (Flow.Series.compile (define table i) source.ownKeys).bind fun _ =>
    .done (.normal (.object i))

theorem keys_fold (table : Table) (o : Object) :
    (table.map fun pair => (pair.1,(Objects.Value.undef))).foldl (fun t p => t.put p.1 (.fresh p.2)) o =
    table.foldl (fun t p => t.put p.1 (.fresh .undef)) o := by
  induction table generalizing o with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem attach_effect (i arg h) : effect (attach i arg) h = ObjectLineage.install h i arg := by
  cases arg with
  | raw v =>
    cases v with
    | object => rfl
    | primitive p => cases p <;> first | rfl | exact convert_effect i _ h
    | symbol id => exact convert_effect i (.symbol id) h
  | data table =>
    rw [attach,sequence,data_effect,keys_fold,ObjectLineage.install]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,define_effect]
    cases defineFields table h i
      (table.foldl (fun t p => t.put p.1 (.fresh .undef)) ({} : Object)).ownKeys <;> rfl
def fresh (proto : V) (arg : PropertiesArg) : Code Answer :=
  match Prototypes.decode proto with
  | none => .done .typeError
  | some p =>
    insist (p != some globalId) <|
    (make {prototype := p}).bind fun i =>
    .read fun t =>
    .write {t with extra := {t.extra with created := i::t.extra.created}} (attach i arg)

theorem fresh_effect (proto arg h) :
    effect (fresh proto arg) h = ordinaryCreate h proto arg := by
  rw [fresh,ordinaryCreate]
  cases Prototypes.decode proto with
  | none => rfl
  | some p =>
    dsimp only
    cases (p != some globalId) with
    | false => rfl
    | true => exact attach_effect _ arg _

def created (proto : V) (arg : PropertiesArg) : Code Answer :=
  (fresh proto arg).bind fun r => report (.created proto r) r

theorem created_effect (proto arg h) :
    effect (created proto arg) h = create h proto arg := by
  rw [created,sequence,fresh_effect,create]
  cases ordinaryCreate h proto arg with
  | none => rfl
  | some pair => cases pair; rfl

end JsProof.Test262.ObjectLineage.LineageFlow
