import Test262TemporalPrimitiveOptionsSyntax

/-!
Previously bound arguments are read from the current heap. Conversion
of a branded difference operand copies its slots. The plural property
hours is not any of the six singular clock fields, so that bag fails
before options are consulted.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrimitiveOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalTypes (TypeErrorInfo Global Clean Bag Stored Sample Attempt Context Available Walk)
open TemporalInvalid (Site New)
open TemporalTypes (wrong parameter)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t u : World S} {f : Family}
  {i j a : ObjectId} {b : Bag} {p : Program} {s : Site} {x : V} {l : List V}
  {z : Text} {o : Option ISO.Reading} {src : Source} {q : Plan} {d : Operand}

inductive Valid (r : Realm) (s : Site) (w : World S) : Operand → Prop where
  | literal {form} : TemporalTypes.Attempt.ok s ⟨form,.type⟩ = true →
      Valid r s w (.expression form)
  | other {k} : TemporalTypes.difference s.op = true → Ready r w s.family k → Valid r s w (.other k)
  | fields {xs k} : s.op = .fromString → (s.family = .monthDay ∨ s.family = .yearMonth) →
      TemporalTypes.represents xs false s.family = true →
      TemporalTypes.scan xs (TemporalTypes.order false s.family) = some .proceed →
      Stored r xs k w → Valid r s w (.bag xs k)
  | hours {n} : s.op = .fromString → s.family = .time → (Literal.integer n).Exact →
      Valid r s w (.hours n)
  | string {src read} : s.op = .fromString → s.family = .yearMonth →
      ISO.Parsed s.family src read → Valid r s w (.formatted src)
  | existing {k} : s.op = .fromString → s.family = .yearMonth →
      Ready r w s.family k → Valid r s w (.existing k)

theorem Valid.keep (h : Valid r s w d) (ext : w.extendsHeap t) : Valid r s t d := by
  cases h with
  | literal ok => exact .literal ok
  | other m h => exact .other m (h.preserved ext)
  | fields m f allowed scan ready => exact .fields m f allowed scan (ready.preserved ext)
  | hours m f n => exact .hours m f n
  | string m f parse => exact .string m f parse
  | existing m f h => exact .existing m f (h.preserved ext)

def hours (r : Realm) (n : Int) : Object :=
  ({prototype := some r.objectProto} : Object).put (key "hours") (.fresh (Literal.integer n).value)

def Missing (r : Realm) (n : Int) (w : World S) (j : ObjectId) :=
  w.heap.node j = some (hours r n) ∧ w.internal j = none ∧
    Reads w.heap j (key "hours") (Literal.integer n).value ∧
    ∀ k, k ∈ TemporalTypes.timeKeys → TemporalTypes.Seen w j k none

theorem missing (r : Realm) (w : World S) (n : Int) (clean : Clean r w) :
    ∃ j t, j = w.heap.nodes.length ∧ t = w.push (hours r n) none ∧
      Missing r n t j ∧ w.extendsHeap t := by
  obtain ⟨_,node,slot,ext⟩ := World.push_state w (hours r n) none
  refine ⟨_,_,rfl,rfl,⟨node,slot,IntrinsicOwn.reads (w := true) (e := true) (c := true)
    node (Object.own_put ..),?_⟩,ext⟩
  obtain ⟨o,base,stop,no⟩ := clean.preserved ext
  intro k member op
  have absent : (hours r n).own k.key = none := by
    cases k <;> first | rfl | contradiction
  exact ⟨_,Search.parent node absent rfl (.missing base (no k) stop),Objects.Read.absent⟩

inductive ReadBefore (r : Realm) (s : Site) (w : World S) :
    Operand → World S → Prop where
  | diff {k t} : TemporalTypes.difference s.op = true → Ready r w s.family k →
      TemporalInvalid.BeforeString r w k false t → ReadBefore r s w (.other k) t
  | fields {xs k} : s.op = .fromString → (s.family = .monthDay ∨ s.family = .yearMonth) →
      Stored r xs k w → TemporalTypes.Access w k xs (TemporalTypes.order false s.family) .proceed →
      ReadBefore r s w (.bag xs k) w
  | string {src read} : s.op = .fromString → s.family = .yearMonth →
      ISO.Parsed s.family src read → ReadBefore r s w (.formatted src) w
  | existing {k} : s.op = .fromString → s.family = .yearMonth →
      Ready r w s.family k → ReadBefore r s w (.existing k) w

end JsProof.Test262.TemporalPrimitiveOptions
