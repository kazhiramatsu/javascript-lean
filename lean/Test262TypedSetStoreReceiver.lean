import Test262TypedSetStoreWrites

/-!
An ordinary array-like source and a target with one internal buffer.
Each write first runs number-hint conversion, then inspects the current
buffer. A detached view ignores a successfully converted value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetStore
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedSetGate (isBig)
open TypedArrays (Capacity Slots Observe)
open TypedArrays.Transfer (branded inspect inspect_iff)
structure State (S : Type) where
  edits : Edits := []
  detached : Bool := false
  data : S

abbrev Memory (S : Type) := Heap (State S)

structure Hooks (S : Type) where
  call : Calls (State S)
  callable : V → Bool

variable {S : Type}

def Hooks.coerce (a : Hooks S) : Conversion.Operations (State S) where
  get h i k := get a.call h i k (.object i) h.nodes.length
  callable _ := a.callable
  call h v self args := do
    let .object i := v | none
    return a.call i self args h

def Hooks.raw (a : Hooks S) (h : Memory S) (v : V) :=
  TypedPrimitive.raw a.coerce Symbols.Constant.toPrimitive.id h v

def asNumber (x : Datum) (h : Memory S) : Option (Outcome (State S) Number) := do
  match ← TypedArrayWrite.scalar false x with
  | .normal (.number n) => return (.normal n,h)
  | .typeError => return (.typeError,h)
  | _ => none

def Hooks.numberOf (a : Hooks S) (h : Memory S) (v : V) :=
  Outcome.after (a.raw h v) asNumber

def recordEdit (h : Memory S) (a : Edit) : Memory S :=
  {h with extra:={h.extra with edits:=a::h.extra.edits}}

def commit (i : Nat) (scalar : Datum) (h : Memory S) : Outcome (State S) Unit :=
  if h.extra.detached then (.normal (),h)
  else (.normal (),recordEdit h ⟨i,scalar,scalar⟩)

def convert (big : Bool) (i : Nat) (d : Datum) (h : Memory S) :
    Option (Outcome (State S) Unit) := do
  match ← TypedArrayWrite.scalar big d with
  | .normal x => return commit i x h
  | .typeError => return (.typeError,h)
  | .throwValue v => return (.throwValue v,h)

def Hooks.put (a : Hooks S) (big : Bool) (h : Memory S) (id i : Nat) (x : V) :
    Option (Outcome (State S) Unit) := do
  guard (id = targetId)
  Outcome.after (a.raw h x) (convert big i)

def box (h : Memory S) : V → Option (Outcome (State S) ObjectId)
  | .object i => some (.normal i,h)
  | .primitive .null | .primitive .undef => some (.typeError,h)
  | _ => none

def ops (k : Family) (n : Nat) (a : Hooks S) : Ops (State S) where
  has i := decide (i = targetId)
  info h i := if i = targetId ∧ h.extra.detached = false then some ⟨n,isBig k⟩ else none
  calls := a.call
  toNumber := a.numberOf
  box := box
  put := a.put (isBig k)
  copy _ _ _ _ _ := none

def slots (n : Nat) (e : Element) (f : Factory) : Slots := fun i =>
  if i = targetId then some (TypedStaticStore.layout n e f).view else none

def load (n : Nat) (e : Element) (h : Memory S) : Observe := fun id =>
  if id = bufferId ∧ h.extra.detached = false then .live (n*e.bytes)
  else .detached

structure Representative (op : Ops (State S)) (n : Nat) (e : Element) (f : Factory) : Prop where
  brand : ∀ i, op.has i = branded (slots n e f) i
  current : ∀ h i, op.info h i = inspect (slots n e f) (load n e h) i

theorem represented {k : Family} {e : Element} {f : Factory} {n : Nat}
    {half : Bool} (a : Hooks S) (single : k ≠ .all)
    (seen : e ∈ k.elements half) (size : (record n e f).length = some n) :
    Representative (ops k n a) n e f := by
  refine ⟨?_,?_⟩
  · intro i
    by_cases yes : i = targetId
    · subst i;rfl
    change decide (i = targetId) = (slots _ _ _ i).isSome
    rw [decide_eq_false yes,slots,ite_eq_right yes];rfl
  intro h i
  change (if i = targetId ∧ h.extra.detached = false then some (Info.mk n (isBig k)) else none) = _
  by_cases yes : i = targetId
  · subst i
    cases cut : h.extra.detached with
    | false =>
      rw [ite_eq_left ⟨rfl,rfl⟩]
      apply Eq.symm
      apply inspect_iff.mpr
      refine ⟨(TypedStaticStore.layout n e f).view,rfl,?_,TypedSetGate.content single seen⟩
      change (Witness.mk _ _ (load n e h bufferId)).length = _
      rw [load,ite_eq_left ⟨rfl,cut⟩]
      exact size
    | true =>
      rw [ite_eq_right (fun z => Bool.noConfusion z.2),inspect,slots,ite_eq_left rfl]
      change none = (do
        let w := Witness.mk targetId (TypedStaticStore.layout n e f).view (load n e h bufferId)
        pure (Info.mk (← w.length) (TypedArrays.Species.big e)))
      rw [load,ite_eq_right (fun z => Bool.noConfusion (cut.symm.trans z.2))];rfl
  rw [ite_eq_right (fun z => yes z.1),inspect,slots,ite_eq_right yes];rfl

variable {a : Hooks S} {h t : Memory S} {v : V} {d result : Datum} {big : Bool} {i : Nat}

theorem put_order {out} (ok : a.put big h targetId i v = some out) :
    Outcome.Follows
      (fun answer => ∃ raw,
        Conversion.Exotic.Converts a.coerce Symbols.Constant.toPrimitive.id h (some .number) v raw ∧
        TypedPrimitive.datum raw = some answer)
      (fun x u z => convert big i x u = some z) out :=
  (Outcome.after_iff (fun ⟨_,_⟩ => TypedPrimitive.raw_iff) (fun _ _ => Iff.rfl)).mp ok

theorem scalar_value (raw : a.raw h v = some (.normal d,t))
    (cast : TypedArrayWrite.scalar big d = some (.normal result)) :
    a.put big h targetId i v = some (commit i result t) := by
  change Outcome.after (a.raw h v) (convert big i) = _
  rw [raw]
  change convert big i d t = _
  rw [convert,cast];rfl

theorem ignored (raw : a.raw h v = some (.normal d,t))
    (cast : TypedArrayWrite.scalar big d = some (.normal result))
    (off : t.extra.detached = true) :
    a.put big h targetId i v = some (.normal (),t) := by
  rw [scalar_value raw cast,commit,ite_eq_left off]

theorem conversion_error (raw : a.raw h v = some (.normal d,t))
    (cast : TypedArrayWrite.scalar big d = some .typeError) :
    a.put big h targetId i v = some (.typeError,t) := by
  change Outcome.after (a.raw h v) (convert big i) = _
  rw [raw]
  change convert big i d t = _
  rw [convert,cast];rfl
end JsProof.Test262.TypedSetStore
