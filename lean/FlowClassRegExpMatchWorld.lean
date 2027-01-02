import FlowClassRegExpMatchAlter

/-! Create the literal after evaluating the argument. The fresh scope
    is used only inside this request, but all heap writes are returned. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchIterator.MatchFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate isolate_eq)
open Flow.Linear.Commands (receipt)
open RegExpMatch (Literal Site)
open RegExpMatch.SpeciesFlow (set set_effect lookup reserve flags define_flags)
open RegExpMatchInput (Change resultText nullish change argument setup Prepared)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpCursor.CursorFlow (literalFields record_effect)
open RegExpSteps.StepFlow (Schedule comparePlan Sequence)
open StringScripts (State World proto)
open StringScripts.StringFlow (Code V allocate)
open SpeciesConstructor (ctorKey)
open StringFlags (Realm)
open Values (Text)
variable {h t : World} {x : Row} {s : Site Unit} {a : V} {l : Literal} {op : Change}

def create (l : Literal) (op : Change) : Plan ObjectId :=
  (RegExpContext.ContextFlow.allocate l.flags).bind fun i =>
  (alter i op).bind fun _ => .done i

def start (x : Row) : Code (Site Unit × V) :=
  (subject x.subject x.change).bind fun arg =>
    .read fun h => (isolate ⟨h,{}⟩ (create x.literal x.change)).bind fun p =>
      .write p.2.heap (.done (⟨p.2,some x.literal.pattern,p.1,false,none⟩,arg))

theorem start_effect (x h) :
    effect (start x) h = (setup h x.literal x.subject x.change).map
      (fun p => (p,p.1.realm.heap)) := by
  rw [start,sequence,subject_effect,setup]
  cases argument h x.subject x.change with
  | none => rfl
  | some pair =>
    obtain ⟨v,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [effect,sequence,isolate_eq,create,sequence,RegExpContext.ContextFlow.allocate_effect]
    cases StringFlags.create ⟨t,{}⟩ x.literal.flags with
    | mk i r =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,alter_effect]
      cases change r i x.change <;> rfl

theorem start_iff :
    Runs machine (start x) h (s,a) t ↔
      setup h x.literal x.subject x.change = some (s,a) ∧ t = s.realm.heap := by
  rw [Flow.Linear.runs_iff,start_effect]
  constructor
  · cases setup h x.literal x.subject x.change with
    | none => intro bad; cases bad
    | some p => intro ok; cases ok; exact ⟨rfl,rfl⟩
  rintro ⟨ok,rfl⟩
  rw [ok];rfl

theorem prepared_iff {txt} :
    setup h l txt op = some (s,a) ↔ Prepared h l txt op s a := by
  refine ⟨RegExpMatchInput.prepared,?_⟩
  rintro ⟨w,i,r,arg,fresh,_,_,_,changed,site⟩
  rw [setup,arg]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [fresh]
  dsimp only
  rw [changed]
  exact congrArg (fun y => some (y,a)) site.symm

end JsProof.Test262.RegExpMatchIterator.MatchFlow
