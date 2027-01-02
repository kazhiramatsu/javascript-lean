import FlowKeyedEffectsGetter

/-!
Capture size, its numeric conversion, has and keys against each
preceding heap. The conversion callback checks both the function
identity and the visible valueOf descriptor before logging a call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEffectsComposition
open Values Objects Flow.Linear KeyedEffects
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : Effects} {e : Edit} {es more : List Edit} {v : V} {b : Bool}
  {a : KeyedTable.State} {i : ObjectId} {h u : World} {arg : Protocol} {x : Exercise}
  {obs : Observation} {r : Keyed.Record} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedEffects.Program} {strict helpers : Bool}


def invoke (p : Layout) (arg : Protocol) (fn self : V) (args : List V) : Hook :=
  .read fun h =>
  match arg.coerced,self with
  | some (_,tag),.object i =>
    insist (decide (fn = .object p.convertFn ∧ args = [])) <|
    fetch (Objects.search h i Conversion.valueOfKey h.nodes.length) fun
      | some ⟨_,.data actual ..⟩ =>
        insist (decide (actual = fn)) <|
        .write (event h tag) (.done (.normal (.primitive (.number arg.count))))
      | _ => .blocked "missing conversion descriptor"
  | _,_ => .blocked "invalid conversion receiver"

theorem invoke_eq (p : Layout) (arg : Protocol) (fn self : V) (args : List V) (h : World) :
    effect (invoke p arg fn self args) h = convertCall p arg h fn self args := by
  unfold invoke convertCall
  rw [effect]
  cases arg.coerced with
  | none => rfl
  | some pair =>
    rcases pair with ⟨_,tag⟩
    cases self with
    | object i =>
      dsimp only
      rw [test];apply continue_eq;intro _
      apply lookup_eq;intro entry
      cases entry with
      | none => rfl
      | some desc =>
        rcases desc with ⟨_,d⟩
        cases d with
        | data => dsimp only;rw [test];rfl
        | _ => rfl
    | _ => rfl

def methods (p : Layout) (arg : Protocol) : Flow.Coercion.Methods Effects Empty Empty where
  get := read p arg
  callable := (conversion p arg).callable
  call := invoke p arg

theorem models (p : Layout) (arg : Protocol) :
    Flow.Coercion.Models machine (methods p arg) (conversion p arg) := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro i k h out t
    change Flow.Runs machine (read p arg i k) h out t ↔ KeyedEffects.get p arg h i k = some (out,t)
    rw [runs_iff,read_eq]
  · intro fn self args h out t
    change Flow.Runs machine (invoke p arg fn self args) h out t ↔
      convertCall p arg h fn self args = some (out,t)
    rw [runs_iff,invoke_eq]

def operations (p : Layout) (arg : Protocol) : KeyedGetRecord.Methods Effects :=
  ⟨read p arg,BufferConversion.numeric (methods p arg) (numeric p arg)⟩

theorem implements (p : Layout) (arg : Protocol) :
    KeyedGetRecord.Models (operations p arg) (ops p arg) :=
  ⟨read_eq p arg,fun v h => BufferConversion.numeric_eq (ops := numeric p arg)
    (models p arg) v h⟩

def record (a : KeyedTable.State) (arg : Protocol) (i : ObjectId) (xs : Keyed.Table) :
    Query.Op (Keyed.Record × World) :=
  let p := layout a arg
  (isolate (realm a arg xs)
    (KeyedGetRecord.prepare (operations p arg) (ops p arg)
      (KeyedTable.slots a) (.object i) (.object p.self))).bind fun
    | (.normal r,h) =>
      insist (decide (r.has = p.hasFn ∧ r.keys = p.keysFn)) (.done (r,h))
    | _ => .blocked "record acquisition threw"

theorem record_eq (a : KeyedTable.State) (arg : Protocol) (i : ObjectId) (xs : Keyed.Table) :
    Query.eval (record a arg i xs) = acquire a arg i xs := by
  rw [record,Query.bind,Query.run,KeyedGetRecord.prepare_eq (implements ..),acquire]
  apply continue_eq;rintro ⟨out,t⟩
  cases out with
  | normal => dsimp only;rw [Query.test];rfl
  | _ => rfl

theorem acquired {table : Keyed.Table} (own : a.table i = some ⟨.set,table⟩) :
    Trace (record a arg i table) () (r,h) () ↔ Acquired a arg table r h := by
  rw [Trace,Query.trace,record_eq,acquire_iff own]

end JsProof.Test262.KeyedEffectsComposition
