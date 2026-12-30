import ObjectIntlOptionBoxKeys
import ObjectIdentityCompare
import ObjectIntlCanonicalTag

/-!
Profiles with stable service data. For arbitrary behavior as a function
of the ordered option reads, prove equality of all observed fields.
The function may omit any field. Both legacy modes are covered.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.OptionBox
open Options (ascii field keys)
open Filter (Memory State record)

def scan (call : Calls State) (h : Memory) : List Key → Option (List Value)
  | [] => some []
  | k::ks => do
    let (.normal v,t) ← get call h 8 k (.object 8) 3 | none
    return v::(← scan call t ks)

theorem Walk.result {call h ks} (ok : Walk call h ks) :
    scan call h ks = some (ks.map fun _ => Value.undef) := by
  induction ok with
  | done => rfl
  | step got _ ih =>
    rw [scan,get_iff.mp got]
    simp only [Option.bind_eq_bind,Option.bind_some,ih,List.map_cons]
    rfl

abbrev Resolution := Format → List Value → Key → Option Values.Datum

def answer : Option Values.Datum → Value
  | some v => .primitive v
  | none => .undef

def project (k : Key) : Option Values.Datum → Object
  | some v => record.put k (.fresh (.primitive v))
  | none => record

def resolve (api : Legacy.Ops State) (enabled : Bool) (f : Format) (tags : Slots)
    (h : Memory) (k : Key) (v : Option Values.Datum) :=
  Legacy.method api enabled f (register tags h.nodes.length f.service)
    (.object h.nodes.length) [] (h.allocate {}).2 fun _ _ t =>
      let (id,u) := t.allocate (project k v)
      some (.normal id,u)

def returns (h : Memory) (k : Key) (v : Option Values.Datum) :=
  ((h.allocate {}).2.allocate (project k v)).2

structure Readback (f : Format) (h : Memory) (k : Key) (v : Option Values.Datum) : Prop where
  constructed : ∀ api mode target x, Legacy.chain api mode (some target) x h.nodes.length
    (h.allocate {}).2 = some (.normal (.object h.nodes.length),(h.allocate {}).2)
  resolved : ∀ api mode tags, resolve api mode f tags h k v =
    some (.normal (h.allocate {}).2.nodes.length,returns h k v)
  read : ∀ call, Get call (returns h k v) (h.allocate {}).2.nodes.length k
    (.object (h.allocate {}).2.nodes.length) 2 (.normal (answer v),returns h k v)

theorem readback (f : Format) (h : Memory) (root : h.node 0 = some {}) (k) (v) :
    Readback f h k v := by
  refine ⟨fun api mode target x => Legacy.constructed api mode target x _ _,?_,?_⟩
  · intro api mode tags
    have brand : register tags h.nodes.length f.service h.nodes.length f.name = true :=
      initialized_here _ _ _
    rw [resolve,Legacy.method,Legacy.branded brand]
    simp only [Outcome.after,Option.bind_some,Outcome.bind]
    rw [accepts brand]
    rfl
  · intro call
    have placed : (returns h k v).node (h.allocate {}).2.nodes.length =
        some (project k v) := Heap.node_allocate _ _
    have clean : (returns h k v).node 0 = some {} :=
      Heap.allocate_preserves (Heap.allocate_preserves root {}) _
    cases v with
    | none => exact ⟨none,.parent placed rfl rfl (.missing clean rfl rfl),.absent⟩
    | some x =>
      exact ⟨some ⟨_,.fresh (.primitive x)⟩,.own placed (Object.own_put _ _ _),.data⟩

def resolved (policy : Resolution) (call : Calls State) (f : Format) (h : Memory)
    (k : Key) : Option (Option Values.Datum) := do
  return policy f (← scan call h (keys f.service)) k

def Paired (policy : Resolution) (call : Calls State) (f : Format)
    (l r : Memory) (k : Key) :=
  ∃ x y, resolved policy call f l k = some x ∧ resolved policy call f r k = some y ∧
    Readback f l k x ∧ Readback f r k y ∧ Identity.same (answer x) (answer y) = true

theorem comparison (policy : Resolution) (call : Calls State) (f : Format)
    (p : Specimen) (k : Key) :
    Paired policy call f (ready false p 0) (ready false p 1) k := by
  let v := policy f ((keys f.service).map fun _ => Value.undef) k
  have same (id) : resolved policy call f (ready false p id) k = some v := by
    rw [resolved,(walk call p id (names f)).result]
    rfl
  have read (id) : Readback f (ready false p id) k v :=
    readback f _ (by cases p <;> rfl) k v
  exact ⟨v,v,same 0,same 1,read 0,read 1,(Identity.same_iff _ _).mpr rfl⟩

structure PairedOptions (f : Format) (p : Specimen) : Prop where
  accepted : Canonical.Admitted (ascii "en-US") (ascii "en-US")
  first : Received false p 0
  second : Received false p 1
  distinct : p = .symbol → p.value 0 ≠ p.value 1
  equal : ∀ policy call k, k ∈ fields f →
    Paired policy call f (ready false p 0) (ready false p 1) (field k)

theorem paired (f : Format) (p : Specimen) : PairedOptions f p :=
  ⟨Canonical.accepted (by rfl),received _ _ _,received _ _ _,
    (by intro eq;cases eq;intro bad;cases bad),fun policy call k _ => comparison policy call f p (field k)⟩

end JsProof.Objects.Intl.OptionBox
