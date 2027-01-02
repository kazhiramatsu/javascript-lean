import FlowClassRegExpAccess
import Test262StringHook

/-! A hook with no formal parameters captures an unmapped arguments
    object. Retain a separate property-read trace for every actual argument. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHook.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode allocate get fire fires)
open RegExpMatch (Lookup)
open RegExpMatch.AccessFlow (checked check_effect)

def capture (self : V) (actuals : List V) : Code Unit :=
  (allocate (object actuals)).bind fun id => .read fun h =>
  .write {h with extra.locals :=
      ⟨"this",self,false⟩ :: ⟨"args",.object id,false⟩ :: h.extra.locals} <|
  .read fun t => .write {t with extra.ticks := "call" :: t.extra.ticks} (.done ())

theorem capture_effect (self actuals h) :
    effect (capture self actuals) h = some ((),save h self actuals) := rfl

def Reads (x : Lookup) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (RegExpMatch.AccessFlow.check x) t) (Flow.VM.start (.done ()) t)

theorem reads_iff {x t} : Reads x t ↔ x.Read t := by
  rw [Reads,Flow.VM.execution_iff,(check_effect ..).run,checked]
  exact ⟨And.left,fun ok => ⟨ok,rfl⟩⟩

def Slots (h : World) (self : V) (args : List V) (t : World) : Prop :=
  (∀ strict, links strict args = []) ∧
    t.extra.count "call" = h.extra.count "call" + 1 ∧
    t.extra.read "this" = some self ∧
    ∃ i, h.node i = none ∧ t.node i = some (object args) ∧
      t.extra.read "args" = some (.object i) ∧
      Reads ⟨i,Assign.lengthKey,.primitive (.number (.ofNat args.length))⟩ t ∧
      ∀ n v, Arguments.atIndex args n = some v → Reads ⟨i,Assign.indexKey n,v⟩ t

theorem slots_iff {h self args t} : Slots h self args t ↔ Captured h self args t :=
  ⟨fun ⟨a,c,x,i,f,n,r,l,values⟩ => ⟨a,c,x,i,f,n,r,reads_iff.mp l,
      fun k v ok => reads_iff.mp (values k v ok)⟩,
   fun ⟨a,c,x,i,f,n,r,l,values⟩ => ⟨a,c,x,i,f,n,r,reads_iff.mpr l,
      fun k v ok => reads_iff.mpr (values k v ok)⟩⟩

theorem capture_slots {self h t} {args : List V} (limit : args.length ≤ Arrays.maxLength)
    (got : Runs machine (capture self args) h () t) : Slots h self args t := by
  rw [Flow.Linear.runs_iff,capture_effect] at got
  cases got
  exact slots_iff.mpr (captured h self limit)

end JsProof.Test262.StringHook.HookFlow
