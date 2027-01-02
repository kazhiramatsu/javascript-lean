import FlowKeyedShapeMethods
import FlowClassOrdinarySet
import FlowLinearSnapshot

/-!
Dispatch the species getter through the ordinary access plans. The
getter preserves its heap. The attempted assignment must be refused
before the getter returns the constructor again in the post-state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedShapeComposition
open Values Objects Flow.Linear KeyedShape
open GeneratorMeta (V key flag num str Probe repack)
open KeyedTable (Brand Initial)
open KeyedTableComposition (expect)
open ObjectBox (World)
open KeyedGate (Trace)
variable {s : Site} {h t : World} {p : Pair} {d : Datum} {q : Probe} {a b : Claim}
  {x : Brand} {args : Initial} {expected writes : Bool} {i : ObjectId} {k : Key}
  {prog : KeyedShape.Program} {use : Helper} {strict : Bool}


def fire : Flow.OrdinaryAccess.Dispatcher ObjectBox.State Empty Empty :=
  fun id value args =>
    if (id = species .map ∨ id = species .set) ∧ args = []
    then .done (.normal value) else .done .typeError

theorem dispatch : Flow.OrdinaryAccess.Dispatches machine fire speciesCall := by
  intro id value args h r t
  change Flow.Runs machine (fire id value args) h r t ↔
    some (speciesCall id value args h) = some (r,t)
  rw [runs_iff,fire,speciesCall]
  split <;> rfl

def read (s : Site) : Code World Unit :=
  (Flow.OrdinaryAccess.get fire s.owner s.key (initialValue s) 1).bind fun
    | .normal v => insist (decide (v = initialValue s)) (.done ())
    | _ => .blocked "species read threw"

theorem read_iff :
    Trace (read s) h () t ↔ KeyedShape.Read h s ∧ t = h := by
  rw [read,KeyedSchedule.joined]
  constructor
  · rintro ⟨result,u,got,ok⟩
    have run := (Flow.OrdinaryAccess.get_iff dispatch ..).mp (Flow.VM.execution_iff.mp got)
    have step := Objects.get_iff.mpr run
    obtain ⟨_,_,actual⟩ := step
    have eq : u = h := species_stateless actual
    subst u
    cases result with
    | normal v =>
      rw [Trace,trace_iff] at ok
      dsimp only at ok
      cases same : decide (v = initialValue s) with
      | false => rw [same] at ok;cases ok
      | true =>
        rw [same] at ok;cases ok
        cases of_decide_eq_true same;exact ⟨Objects.get_iff.mpr run,rfl⟩
    | _ => exact False.elim (KeyedSchedule.denied ok)
  · rintro ⟨got,eq⟩
    subst t
    refine ⟨.normal (initialValue s),h,Flow.VM.execution_iff.mpr
      ((Flow.OrdinaryAccess.get_iff dispatch ..).mpr (Objects.get_iff.mp got)),?_⟩
    dsimp only
    rw [decide_eq_true rfl];exact trace_iff.mpr rfl

theorem read_complete (ok : KeyedShape.Read h s) : KeyedShape.read h s = some () := by
  exact repack (Objects.get_iff.mp ok) (by dsimp only;rw [decide_eq_true rfl];rfl)

def refuse (s : Site) : Code World Unit :=
  (Flow.OrdinaryAccess.set fire s.owner s.key trial (initialValue s) 1).bind fun
    | .normal false => .done ()
    | _ => .blocked "species write was not refused"

theorem refuse_iff :
    Trace (refuse s) h () t ↔
      Objects.Set speciesCall h s.owner s.key trial (initialValue s) 1 (.normal false,t) := by
  rw [refuse,KeyedSchedule.joined]
  constructor
  · rintro ⟨result,u,put,ok⟩
    have wrote := (Flow.OrdinaryAccess.set_iff dispatch ..).mp (Flow.VM.execution_iff.mp put)
    cases result with
    | normal b =>
      cases b with
      | false => cases (KeyedSchedule.finish.mp ok).2;exact Objects.set_iff.mpr wrote
      | true => exact False.elim (KeyedSchedule.denied ok)
    | _ => exact False.elim (KeyedSchedule.denied ok)
  · intro ok
    exact ⟨.normal false,t,Flow.VM.execution_iff.mpr
      ((Flow.OrdinaryAccess.set_iff dispatch ..).mpr (Objects.set_iff.mp ok)),trace_iff.mpr rfl⟩

def readonly (s : Site) : Code World Unit :=
  Flow.Linear.require (s.slot = .species) <|
  (read s).bind fun _ => (refuse s).bind fun _ => read s

theorem readonly_iff :
    Trace (readonly s) h () t ↔ Readonly h s t := by
  rw [readonly,KeyedSchedule.checked,KeyedProbe.then_iff]
  constructor
  · rintro ⟨kind,u,first,rest⟩
    obtain ⟨start,eq⟩ := read_iff.mp first
    subst u
    obtain ⟨z,write,last⟩ := KeyedProbe.then_iff.mp rest
    obtain ⟨after,eq⟩ := read_iff.mp last
    subst z
    exact ⟨kind,start,refuse_iff.mp write,after,fun bad => nomatch bad⟩
  · rintro ⟨kind,start,put,last,_⟩
    exact ⟨kind,h,read_iff.mpr ⟨start,rfl⟩,KeyedProbe.then_iff.mpr
      ⟨t,refuse_iff.mpr put,read_iff.mpr ⟨last,rfl⟩⟩⟩

theorem readonly_complete (ok : Readonly h s t) : KeyedShape.readonly h s = some t := by
  obtain ⟨kind,start,put,last,_⟩ := ok
  exact repack (x := ()) (by rw [decide_eq_true kind];rfl)
    (repack (read_complete start) (repack (Objects.set_iff.mp put) (repack (read_complete last) rfl)))

end JsProof.Test262.KeyedShapeComposition
