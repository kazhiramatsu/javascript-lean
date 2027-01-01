import JSiteDataAll

/-!
Identify the extra data inspected by the whole-table check. Ordinary
string-key clients observe representable names only. A separate condition
covers other keys, including symbols in the shared object representation.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s : State} {l : E .t_object_loc} {c m : T} {o : Objects.Object}

def AllDataReads (cfg : Input) (ctx : Typed.Context) (s : State)
    (l : E .t_object_loc) (o : Objects.Object) : Prop :=
  ∀ {u : Text} (valid : Text.Representable u) {v : Objects.Value} {w e a : Bool},
    o.own (.string u) = some (.data v w e a) →
    ∀ out, Execution.Derives cfg (.expr s ctx (F.spec_object_get_2 l (HeapReplay.key valid.1)) out) →
      OutputOK (.expr s ctx (F.spec_object_get_2 l (HeapReplay.key valid.1)) out)

def ReadableKey (k : Objects.Key) : Prop := ∃ u, k = .string u ∧ Text.Representable u

def OtherData (s : T) (o : Objects.Object) : Prop :=
  ∀ {k v w e a}, o.own k = some (.data v w e a) → ¬ ReadableKey k → Value s (.val v)

theorem own_reads_iff (hs : StateOK s.val)
    (ready : HeapReplay.Ready s l o c m) (ordinary : Ordinary (record o c m))
    (cfg : Input) (ctx : Typed.Context) :
    ES5Own s.val l.val ↔ AllDataReads cfg ctx s l o ∧ OtherData s.val o := by
  constructor
  · intro all
    constructor
    · intro u valid v w e a found
      exact (ordinary_all_iff hs ready ordinary valid.1 found cfg ctx).mpr (all.read ready.found found)
    · intro k v w e a found _
      exact all.read ready.found found
  · rintro ⟨reads,other⟩
    apply ES5Own.edited hs ready.found
    intro k d found
    cases d with
    | accessor g w e a => exact (hs.record_body ready.found).own k _ found
    | data v w e a =>
      by_cases visible : ReadableKey k
      · obtain ⟨u,rfl,good⟩ := visible
        exact (ordinary_all_iff hs ready ordinary good.1 found cfg ctx).mp (reads good found)
      · exact other found visible

theorem properties_iff (hs : StateOK s.val)
    (ready : HeapReplay.Ready s l o c m) (ordinary : Ordinary (record o c m))
    (visible : ∀ {k v w e a}, o.own k = some (.data v w e a) → ReadableKey k)
    (cfg : Input) (ctx : Typed.Context) :
    propertiesOK o = true ↔ AllDataReads cfg ctx s l o := by
  rw [← hs.es5_iff ready.found,own_reads_iff hs ready ordinary cfg ctx]
  exact ⟨And.left,fun reads => ⟨reads,fun hit hidden => False.elim (hidden (visible hit))⟩⟩

end JsProof.JSCert.Typed.Invariant.PropertyRead
