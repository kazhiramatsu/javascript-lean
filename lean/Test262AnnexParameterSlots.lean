import Test262AnnexScriptWrites
import Test262AnnexBarrierAssertions

/-!
Global var slots hold snapshots. An assignment must resolve to an existing writable data property and preserve all attributes, other names, the function table and the local environment. A sameValue check updates only the successful comparison counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexParameter
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)

def declare : List String → Objects.Object → Option Objects.Object
  | [],g => some g
  | x::xs,g => do declare xs (← LexicalDynamic.declare g (key x) false)

def Slot (s : State) (name : String) (v : V) :=
  s.globals.own (key name) = some (.data v true true false)

def store (name : String) (v : V) (s : State) : Option State := do
  let g ← AnnexEval.overwrite s.globals name v
  pure {s with globals := g}

def Stored (name : String) (v : V) (s t : State) :=
  ∃ old e c, s.globals.own (key name) = some (.data old true e c) ∧
    t = {s with globals := s.globals.put (key name) (.data v true e c)}

theorem stored_iff : store name v s = some t ↔ Stored name v s t := by
  constructor
  · intro ok
    obtain ⟨_,written,eq⟩ := unpack ok
    obtain ⟨_,_,_,had,rfl⟩ := AnnexEval.overwrite_iff.mp written
    cases eq
    exact ⟨_,_,_,had,rfl⟩
  · rintro ⟨_,_,_,had,rfl⟩
    exact repack (AnnexEval.overwrite_iff.mpr ⟨_,_,_,had,rfl⟩) rfl

theorem Slot.read (slot : Slot s name v) : AnnexEval.own s.globals name = some v := by
  rw [AnnexEval.own,slot]; rfl

theorem Slot.store (had : Slot s name old) (op : Stored name v s t) : Slot t name v := by
  obtain ⟨_,_,_,prior,rfl⟩ := op
  cases had.symm.trans prior
  exact Objects.Object.own_put ..

theorem Slot.keep (had : Slot s name old) (op : Stored other v s t)
    (diff : key name ≠ key other) : Slot t name old := by
  obtain ⟨_,_,_,_,rfl⟩ := op
  exact (Objects.Object.own_put_other _ diff _).trans had

theorem Stored.frames (op : Stored name v s t) :
    t.locals = s.locals ∧ t.functions = s.functions ∧ t.returns = s.returns ∧
    t.checked = s.checked := by
  obtain ⟨_,_,_,_,rfl⟩ := op
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Stored.cell (op : Stored name v s t) (had : Cell home x s value)
    (diff : key x.spelling ≠ key name) : Cell home x t value := by
  obtain ⟨_,_,_,_,rfl⟩ := op
  cases home with
  | caller => exact ⟨had.1,(Objects.Object.own_put_other _ diff _).trans had.2⟩
  | global => exact ⟨(Objects.Object.own_put_other _ diff _).trans had.1,had.2⟩

theorem Slot.aliases (had : Slot s name old)
    (op : AnnexEval.Aliases decl home false xs s t)
    (distinct : ∀ x : Name, key name ≠ key x.spelling) : Slot t name old := by
  induction op with
  | nil => exact had
  | skip _ _ ih => exact ih had
  | @accept x _ _ _ _ _ created _ ih =>
    apply ih
    cases home with
    | caller =>
      rw [AnnexEval.ensure] at created
      split at created <;> cases created <;> exact had
    | global =>
      obtain ⟨_,made,eq⟩ := unpack created
      cases eq
      rw [LexicalDynamic.declare] at made
      split at made
      next => cases made; exact had
      next =>
        split at made
        next => cases made; exact (Objects.Object.own_put_other _ (distinct x) _).trans had
        next => cases made

def assertValue (s : State) (v expected : V) : Option State := do
  guard (Properties.same v expected)
  pure {s with checked := s.checked+1}

theorem asserted_iff : assertValue s v expected = some t ↔
    v = expected ∧ t = {s with checked := s.checked+1} := by
  constructor
  · intro ok
    obtain ⟨_,same,eq⟩ := unpack ok
    exact ⟨(Properties.same_iff ..).mp (allowed same),(Option.some.inj eq).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact repack (permit ((Properties.same_iff ..).mpr rfl)) rfl

end JsProof.Test262.AnnexParameter
