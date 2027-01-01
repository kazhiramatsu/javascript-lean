import FlowClassLiteralProperty

/-! An object is allocated before processing its entries. Computed and
    non-computed properties share a left-to-right sequence. The optional
    assignment after eval runs on the store left by the sequence. -/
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

theorem sequence_effect (i es h) :
    effect (Flow.Series.compile (install i) es) h = (entries h i es).map receipt :=
  Flow.Linear.Commands.series (run := fun h e => e.run h i) (walk := fun h es => entries h i es)
    (install_effect i) (fun _ => rfl) (fun _ _ _ => rfl) h es

def literal (es : Literal) : Code V :=
  insist (validLiteral es) <|
  (emit fresh).bind fun i =>
  (Flow.Series.compile (install i) es).bind fun _ => .done (.object i)

theorem built_effect (es h) : effect (literal es) h = build h es := by
  rw [literal,build]
  cases validLiteral es with
  | false => rfl
  | true =>
    rw [show insist true = (id : Code V → Code V) from rfl]
    dsimp only [id]
    rw [sequence,Flow.Linear.emit_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,sequence_effect]
    cases entries (fresh h).2 (fresh h).1 es <;> rfl

def evalText (src : Text) : Code V :=
  fetch (parseInner src) fun inner =>
  (literal inner.entries).bind fun v =>
  match inner.form with
  | .assignment x => (save x v).bind fun _ => .done v
  | .grouped => .done v

theorem eval_effect (src h) : effect (evalText src) h = evaluate h src := by
  rw [evalText,evaluate]
  cases parseInner src with
  | none => rfl
  | some inner =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,built_effect]
    cases build h inner.entries with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases inner.form with
      | grouped => rfl
      | assignment x =>
        dsimp only
        rw [sequence,saved]
        cases bind t x v <;> rfl

def describe (x : String) (k : Text) : Code V :=
  (receiverOf x).bind fun i =>
  .read fun h => fetch (h.node i) fun o =>
  match o.own (.string k) with
  | none => .done .undef
  | some d =>
    let (j,t) := h.allocate (DescriptorScripts.attributes d)
    .write {t with extra.descriptors := j :: h.extra.descriptors} (.done (.object j))

theorem described (x k h) : effect (describe x k) h = snapshot h x k := by
  have seen := receiver_effect x h
  unfold Reads at seen
  rw [describe,sequence,seen,snapshot]
  cases receiver h x with
  | none => rfl
  | some i =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
    cases h.node i with
    | none => rfl
    | some o =>
      dsimp only [fetch,Option.bind_some]
      cases o.own (.string k) <;> rfl

def initialValue : Initial → Code V
  | .source s => create false s
  | .opaque item => emit fun h => item.create h
  | .literal es => literal es
  | .evalText src => evalText src
  | .snapshot x k => describe x k

theorem init_effect (e h) : effect (initialValue e) h = e.eval h := by
  cases e with
  | source => exact create_effect ..
  | «opaque» => rfl
  | literal => exact built_effect ..
  | evalText => exact eval_effect ..
  | snapshot => exact described ..

end JsProof.Test262.ObjectLiteral.LiteralFlow
