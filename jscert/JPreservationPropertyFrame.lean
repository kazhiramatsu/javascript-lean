import JPreservationPropertyAssign

/-!
The assignment frame compares ordinary observations of the two
concrete stores. It preserves every environment, slot, unrelated
object and differently named own entry, including symbol keys.
A SameValue assignment preserves even the raw state representation.
-/
namespace JsProof.JSCert.Typed.Invariant.Property
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

open JsProof.JSCert.Source
open Local (Response Query)
open Script.Global (method has_method DescriptorAt own_known atom_clean text_clean bit_out)
variable {word : Values.Text} {base : Objects.Value} {w enum conf : Bool}
  {addr : E .t_object_loc} {key : E .t_string}

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}

variable {item : Objects.Value} {obj : Objects.Object} {c : T}
open Objects (Descriptor)
open Objects.Properties (Fields)


def readOwn (s l : T) (q : Objects.Key) : Option Descriptor :=
  match (getObj s l).atN 0 with
  | .obj o => o.own q
  | _ => none

structure Frame (st post : St) (addr : E .t_object_loc) (word : Values.Text) : Prop where
  state : StateOK post.val
  later : Later st.val post.val
  env : post.val.atN 1 = st.val.atN 1
  supply : post.val.atN 2 = st.val.atN 2
  slots : ∀ k, slot (getObj post.val addr.val) k = slot (getObj st.val addr.val) k
  elsewhere : ∀ l, l ≠ addr.val → getObj post.val l = getObj st.val l
  others : ∀ q, q ≠ .string word → readOwn post.val addr.val q = readOwn st.val addr.val q

theorem Frame.refl (state : StateOK st.val) :
    Frame st st addr word :=
  ⟨state,.refl _,rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Frame.trans {last : St} (f : Frame st post addr word) (g : Frame post last addr word) :
    Frame st last addr word :=
  ⟨g.state,f.later.trans g.later,g.env.trans f.env,g.supply.trans f.supply,
    fun k => (g.slots k).trans (f.slots k),
    fun l ne => (g.elsewhere l ne).trans (f.elsewhere l ne),
    fun q ne => (g.others q ne).trans (f.others q ne)⟩

theorem Frame.descriptor {desc : Descriptor} (heap : HeapReplay.Ready st addr obj c m) (valid : Values.Text.Valid word)
    (state : StateOK st.val) (safe : LiveDescriptor st.val desc) :
    Frame st (heap.put valid desc) addr word := by
  have hold := state.put_descriptor heap.found safe word
  have hit := (heap.afterPut valid desc).found
  obtain ⟨n,a⟩ := state.allocation
  refine ⟨hold.1,hold.2,?_,?_,?_,?_,?_⟩
  · exact (RecordEdit.fixed (b := obj.put (.string word) desc) a heap.found rfl).env
  · change (store st.val addr.val (record (obj.put (.string word) desc) c m)).atN 2 = _
    obtain ⟨_,_,shape⟩ := a.layout
    rw [shape]
    rfl
  · intro k
    rw [hit,heap.found]
    rfl
  · intro l ne
    change getObj (store st.val addr.val (record (obj.put (.string word) desc) c m)) l = _
    obtain ⟨objs,env,shape⟩ := a.layout
    have u : UniqueKeys objs := by
      have raw := a.objects.1
      rw [shape] at raw
      exact raw
    rw [shape]
    exact getKey_other u ne _ _
  · intro q ne
    unfold readOwn
    rw [hit,heap.found]
    exact obj.own_put_other ne _

theorem Frame.data (heap : HeapReplay.Ready st addr obj c m) (valid : Values.Text.Valid word)
    (state : StateOK st.val) (value : Value st.val (.val item)) :
    Frame st (heap.put valid (.data item w enum conf)) addr word :=
  Frame.descriptor heap valid state value.linked

theorem edit_frame (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (state : StateOK st.val) (value : Value st.val (.val item)) :
    Frame st (edited heap valid base item enum conf) addr word := by
  unfold edited
  split
  · exact .refl state
  · exact .data heap valid state value

theorem edit_read (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word)
    (old : obj.own (.string word) = some (.data base true enum conf)) :
    readOwn (edited heap valid base item enum conf).val addr.val (.string word) =
      some (.data item true enum conf) := by
  unfold edited
  split
  next h =>
    unfold readOwn
    rw [heap.found,←h]
    exact old
  next =>
    unfold readOwn
    rw [(heap.afterPut valid _).found]
    exact obj.own_put _ _

theorem changed_iff (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word)
    (old : obj.own (.string word) = some (.data base true enum conf)) :
    edited heap valid base item enum conf = st ↔ base = item := by
  constructor
  · intro same
    have read := edit_read (item := item) heap valid old
    rw [same] at read
    unfold readOwn at read
    rw [heap.found] at read
    exact (Descriptor.data.inj (Option.some.inj (old.symm.trans read))).1
  · exact fun h => ite_eq_left h

end JsProof.JSCert.Typed.Invariant.Property
