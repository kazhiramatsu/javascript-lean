import JModelIteratorLiveMutation

/-!
Track ignored results, constructor checks on thrown objects and ordered done/value reads. The checked path requires present data slots even for undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReplacement
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data Response)
open GeneratorMeta (V key guarded)
open Iteration.Helper (Request)
open IteratorClosure (on closedKey)
open IteratorLive (Body Definition Table Setup Command Wanted)
open IteratorFrom (ObjectResult initial)
open IteratorObserved (Field Fields)
variable {i j fn : ObjectId} {h t : Memory} {result : Objects.Completion V}
  {b : Body} {self v : V} {args : List V} {q : Request} {fixed : Bool} {fs : Table}
  {s z : IteratorLive.State} {st : Setup} {a : Definition} {cmd : Command}
  {commands : List Command} {p : IteratorLive.Program} {out : Response} {want : Wanted}
open IteratorObserved (data_iff property_iff)
open IteratorLive (Expected expect)

def Observe (fixed : Bool) : Wanted → Response → Prop
  | .ignored,(.normal _,_) => True
  | .error label,(.throwValue (.object i),h) =>
    ∃ ctor, IteratorPlan.initial.extra.errors.lookup label = some ctor ∧
      Field fixed IteratorTrace.call h i (key "constructor") (.object ctor)
  | .fields fields,(.normal (.object i),h) => Fields fixed h i fields
  | _,_ => False

theorem observe_iff : Observe false want out ↔ Expected want out := by
  constructor
  · intro ok
    unfold Observe at ok
    split at ok
    · exact .ignored
    · obtain ⟨c,lookup,hit⟩ := ok
      exact .error lookup (property_iff.mp hit)
    · exact IteratorObserved.result_iff.mp ok
    · cases ok
  · intro ok
    cases ok with
    | ignored => exact True.intro
    | error lookup hit => exact ⟨_,lookup,property_iff.mpr hit⟩
    | fields done val =>
      exact ⟨property_iff.mpr done,property_iff.mpr val⟩

theorem observe_checked : Observe true want out ↔ expect want out = true := by
  unfold Observe
  split
  · exact ⟨fun _ => rfl,fun _ => True.intro⟩
  · rename_i label i h
    rw [expect,IteratorTrace.found]
    cases found : IteratorPlan.initial.extra.errors.lookup label with
    | none =>
      constructor
      · rintro ⟨_,bad,_⟩; cases bad
      · intro bad; cases bad
    | some c =>
      constructor
      · rintro ⟨_,eq,hit⟩
        cases eq
        exact decide_eq_true (data_iff.mp hit)
      · intro hit
        exact ⟨c,rfl,data_iff.mpr (of_decide_eq_true hit)⟩
  · exact IteratorObserved.checked
  · refine ⟨False.elim,fun ok => ?_⟩
    have observed := IteratorLive.expected ok
    rename_i _ _ plain raised fields
    cases observed with
    | ignored => exact plain _ _ rfl rfl
    | error => exact raised _ _ _ rfl rfl
    | fields => exact fields _ _ _ rfl rfl

theorem weaker (ok : Observe true want out) : Observe false want out :=
  observe_iff.mpr (IteratorLive.expected (observe_checked.mp ok))

end JsProof.JSCert.Registered.IteratorReplacement
