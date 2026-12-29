import Test262JSONSlice
import Test262JSONProbe

/-! A three-argument reviver that inspects the context prototype,
own keys and source descriptor. Realize the private context on any
heap. The helper cannot modify any earlier object, and no reference
to the context is returned. This fragment requires ECMA-262 (2026). -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONContext
open Objects
open Values (Text)
open GeneratorMeta (V Store)
open Objects.Reviver (Context sourceKey)

abbrev Sources := List (Option Text)
abbrev State := Heap Nat

def wanted (sources : Sources) (index : Nat) :=
  (sources.drop index).head?.join

def Probed (h : State) (i : ObjectId) (raw : Text) :=
  ∃ test after,
    Classes.Fields.trial none (.primitive (.text raw)) = some test ∧
    JSONProbe.Tested JSONReviver.noGetters true h i sourceKey
      (.primitive (.text raw)) test after ∧
    after.extra = h.extra ∧ ∀ j, j ≠ i → after.node j = h.node j

def Realized (before : State) (ctx : Context) (expects : Option Text) : Prop :=
  let o : Object := ctx.image 0
  let (i,h) := before.allocate o
  before.node i = none ∧ h.node i = some o ∧
    (∀ j obj, before.node j = some obj → h.node j = some obj) ∧
    (∀ r, Lineage.objectGet r h (.object i) = some (Objects.Completion.normal (Objects.Value.object 0),h)) ∧
    match expects with
    | none => o.ownKeys = [] ∧ o.own sourceKey = none
    | some raw => o.ownKeys = [sourceKey] ∧
      o.own sourceKey = some (Descriptor.fresh (.primitive (.text raw))) ∧ Probed h i raw

theorem text_trial (raw : Text) :
    ∃ test, Classes.Fields.trial none (.primitive (.text raw)) = some test := by
  change ∃ test, Classes.WithProperties.trial (.primitive (.text raw)) = some test
  let old := Objects.Value.primitive (.text raw)
  let unlikely := Objects.Value.primitive (.text ((bytes "unlikelyValue").map Char.toNat))
  let alternate := Objects.Value.primitive (.text ((bytes "unlikelyValue2").map Char.toNat))
  change ∃ test, (if old = unlikely then some alternate else some unlikely) = some test
  by_cases eq : old = unlikely
  · exact ⟨alternate,ite_eq_left eq⟩
  · exact ⟨unlikely,ite_eq_right eq⟩

theorem realized (s : State) (ctx : Context) : Realized s ctx ctx.source := by
  obtain ⟨fresh,hit,frame⟩ := Reviver.fresh_context s 0 ctx
  refine ⟨fresh,hit,frame,?_,?_⟩
  · intro r
    rw [Lineage.object_agrees,Lineage.reflectGet,Lineage.direct,hit]
    cases ctx with
    | mk value => cases value <;> rfl
  · cases ctx with
    | mk value =>
      cases value with
      | none => exact ⟨rfl,rfl⟩
      | some raw =>
        have own : (Context.image ⟨some raw⟩ 0).own sourceKey =
            some (.fresh (.primitive (.text raw))) := Reviver.source_slot _ _
        obtain ⟨test,picked⟩ := text_trial raw
        obtain ⟨after,probe,localState,unchanged⟩ :=
          JSONProbe.tested hit own rfl picked JSONReviver.noGetters true
        exact ⟨rfl,own,test,after,picked,probe,localState,unchanged⟩

def call (sources : Sources) (s : State) (v : V) : Option Context → Option (Outcome Nat V)
  | none => none
  | some ctx =>
    if ctx.source = wanted sources s.extra ∧ s.extra < 9007199254740991 then
      some (.normal v,{s with extra := s.extra+1})
    else none

def world (sources : Sources) (input : Store) : Reviver.Ops Nat :=
  { JSONReviver.ordinary input JSONReviver.noGetters (fun _ _ _ _ => none) with
    call := fun s _ _ v ctx => call sources s v ctx }

def Checked (sources : Sources) (input : Store) :=
  ∀ {s i name v context out}, (world sources input).call s i name v context = some out →
    ∃ ctx, context = some ctx ∧ ctx.source = wanted sources s.extra ∧
      (∀ fresh, Realized fresh ctx (wanted sources s.extra)) ∧ s.extra < 9007199254740991 ∧
      out = (.normal v,{s with extra := s.extra+1})

theorem checked (sources : Sources) (input : Store) : Checked sources input := by
  intro s i name v context out ok
  change call sources s v context = some out at ok
  cases context with
  | none => cases ok
  | some ctx =>
    rw [call] at ok
    by_cases usable : ctx.source = wanted sources s.extra ∧ s.extra < 9007199254740991
    · rw [ite_eq_left usable] at ok
      exact ⟨ctx,rfl,usable.1,fun h => usable.1 ▸ realized h ctx,
        usable.2,(Option.some.inj ok).symm⟩
    · rw [ite_eq_right usable] at ok; cases ok

theorem needs_context (sources : Sources) (input : Store) (s : State) (i name v) :
    (world sources input).call s i name v none = none := rfl

end JsProof.Test262.JSONContext
