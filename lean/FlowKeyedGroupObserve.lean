import FlowKeyedGroupInspect

/-!
Counters remain observable after an abrupt completion. All other
checks require a materialized output. Each list suffix sees exactly
the same register snapshot and output as its prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedGroupComposition
open Values Objects Flow.Linear KeyedGroup
open GeneratorMeta (V key num flag guarded unpack repack)
open Keyed.Groups (Mode Rows Request)
open KeyedGate (Trace)
open KeyedSet (Enough)
open ObjectBox (World)
variable {x : Exercise} {h t : Memory} {out : Finished x} {m : Mode} {gs : Rows}
  {r : Registers} {v k : V} {vs : List V} {o : Output} {u : Option Output} {c : Check}
  {cs : List Check} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedGroup.Program} {use : Use} {strict : Bool}


theorem inspect_complete (ok : Inspected m r o c) :
    KeyedGroup.inspect m r o c = some () := by
  cases c with
  | calls | closes => cases ok
  | size =>
    rw [KeyedGroup.inspect,← size_eq]
    exact size_iff.mpr ok
  | distinct => exact passed ok
  | «instance» =>
    obtain ⟨_,got,_,eq⟩ := ok
    exact repack got (passed eq)
  | prototype =>
    obtain ⟨n,hit,eq⟩ := ok
    have did : Lineage.direct o.env.heap o.id =
        some (.normal (Prototypes.encode n.prototype),o.env.heap) :=
      Lineage.direct_iff.mpr ⟨n,hit,rfl⟩
    exact repack did (passed eq)
  | inherited => exact KeyedTable.verify_iff.mpr ok
  | keys =>
    obtain ⟨vs,es,seq⟩ := ok
    have got := keys_iff.mpr seq
    rw [keys_eq] at got
    exact repack es (repack got (passed rfl))
  | items =>
    obtain ⟨k,vs,ke,es,cmp⟩ := ok
    have got := compare_iff.mpr cmp
    rw [compare_eq] at got
    exact repack ke (repack es got)

def check (m : Mode) (r : Registers) (u : Option Output) : Check → Query.Op Unit
  | .calls d => test (decide (num r.calls = Value.primitive d))
  | .closes d => test (decide (num r.closes = Value.primitive d))
  | c => fetch u fun o => inspect m r o c

theorem check_eq (m : Mode) (r : Registers) (u : Option Output) (c : Check) :
    Query.eval (check m r u c) = KeyedGroup.check m r u c := by
  cases c with
  | calls | closes => exact test_eq _
  | _ =>
    unfold check KeyedGroup.check
    rw [Query.lookup]
    exact continue_eq fun _ => inspect_eq ..

theorem check_iff : Query.eval (check m r u c) = some () ↔ Observed m r u c := by
  rw [check_eq]
  refine ⟨check_sound,?_⟩
  intro ok
  cases c with
  | calls | closes => exact passed ok
  | _ =>
    obtain ⟨_,rfl,did⟩ := ok
    exact inspect_complete did

def verify (m : Mode) (r : Registers) (u : Option Output) :=
  KeyedSchedule.schedule (check m r u)

theorem verify_eq (m : Mode) (r : Registers) (u : Option Output) (cs : List Check) :
    Query.eval (verify m r u cs) = KeyedGroup.verify m r u cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    change Query.eval ((check m r u a).bind fun _ => verify m r u cs) = _
    rw [Query.bind,check_eq,ih,KeyedGroup.verify]

theorem verify_iff :
    Query.eval (verify m r u cs) = some () ↔ ∀ c, c ∈ cs → Observed m r u c := by
  refine ⟨fun ok => verify_sound ((verify_eq ..).symm.trans ok),?_⟩
  intro all
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    change Query.eval ((check m r u a).bind fun _ => verify m r u cs) = _
    rw [Query.bind]
    exact repack (check_iff.mpr (all a (.head _))) (ih fun c mem => all c (.tail _ mem))

theorem verify_append {rest : List Check} :
    Trace (verify m r u (cs ++ rest)) () () () ↔
      Trace (verify m r u cs) () () () ∧ Trace (verify m r u rest) () () () :=
  KeyedSchedule.append.trans ⟨fun ⟨⟨⟩,both⟩ => both,fun both => ⟨(),both⟩⟩

end JsProof.Test262.KeyedGroupComposition
