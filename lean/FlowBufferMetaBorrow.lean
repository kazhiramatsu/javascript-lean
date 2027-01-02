import FlowBufferMetaLookup

/-!
Lookup of Function.prototype.call uses the extracted function as
receiver. The second call borrows the getter with the supplied object.
The descriptor's fresh identity and every intervening heap are kept.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferMetaComposition
open Objects BufferMeta Flow.Linear
open GeneratorMeta (World V key flag Store)
open DataViewFlow (Trace)
variable {p : BufferMeta.Program} {h t : World} {i f : ObjectId} {q : Expected}
    {r : BufferMeta.Result} {strict helper : Bool}


def dispatch (f : ObjectId) (self : V) : Code World V :=
  (read f (key "call") 2).bind fun
    | .normal (.object m) =>
      .read fun h =>
        insist (m == method && (h.role f).callable) <|
          (heap.lift id (fire f self [])).bind fun
            | .normal value => .done value
            | _ => .blocked "abrupt getter"
    | _ => .blocked "call missing"

theorem dispatch_eq (h : World) (f : ObjectId) (self : V) :
    effect (dispatch f self) h = BufferMeta.dispatch h f self := by
  rw [dispatch,BufferMeta.dispatch]
  apply after_read
  intro c z
  cases c with
  | normal v =>
    cases v with
    | object m =>
      dsimp only
      rw [effect,test]
      apply continue_eq
      intro _
      rw [sequence,lift_eq,implementation_eq (dispatches f self []),Option.map_some]
      dsimp only [heap,projection,id,Bind.bind,Option.bind]
      cases invoke f self [] z with
      | mk result after => cases result <;> rfl
    | _ => rfl
  | _ => rfl

theorem borrowed (enabled : Bool) (self : V) :
    Trace (dispatch getter self) (initial enabled) self (initial enabled) := by
  rw [Trace,trace_iff,dispatch_eq]
  exact dispatched enabled self

theorem extracted (enabled : Bool) (self : V) :
    ∃ t, Trace accessor (initial enabled) getter t ∧
      t.heap.nodes.length = (initial enabled).heap.nodes.length + 1 ∧
      Trace (dispatch getter self) t self t := by
  obtain ⟨t,extracted,added,hit⟩ := accessor_called enabled self
  refine ⟨t,?_,added,?_⟩
  · rw [Trace,trace_iff,accessor_eq];exact extracted
  · rw [Trace,trace_iff,dispatch_eq];exact hit

def inspect (i : ObjectId) (q : Expected) : Code World Unit :=
  (read i (key "name") 1).bind fun
    | .normal v => (GeneratorMetaComposition.probe i (key "name") q.probe).bind fun
      | .data old false false true => insist (Properties.same v old) (.done ())
      | _ => .blocked "wrong descriptor"
    | _ => .blocked "abrupt name"

theorem inspection_iff : Trace (inspect i q) h () t ↔ Inspected h i q t := by
  rw [Trace,trace_iff,← inspect_iff,inspect,sequence,read_eq,BufferMeta.inspect]
  cases Objects.get invoke h.heap i (key "name") (.object i) 1 with
  | none => constructor <;> intro bad <;> cases bad
  | some result =>
    obtain ⟨c,z⟩ := result
    cases c with
    | normal v =>
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [sequence,GeneratorMetaComposition.probe_eq]
      cases q.probe.run {h with heap := z} i (key "name") with
      | none => constructor <;> intro bad <;> cases bad
      | some result =>
        obtain ⟨d,u⟩ := result
        cases d with
        | accessor => constructor <;> intro bad <;> cases bad
        | data old wr en co =>
          cases wr <;> cases en <;> cases co <;> try (constructor <;> intro eq <;> cases eq)
          dsimp only [Bind.bind,Option.bind]
          cases Properties.same v old <;> constructor <;> intro eq <;> cases eq <;> rfl
    | _ => constructor <;> intro bad <;> cases bad

end JsProof.Test262.BufferMetaComposition
