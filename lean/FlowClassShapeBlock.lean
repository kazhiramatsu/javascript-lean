import FlowClassShapeThrow

/-! The initialized right-hand side of an assignment survives a
    rejected set. Both paths dispatch the inherited accessor, catch
    TypeError and check the allocated error's constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassShape.ShapeFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow renaming Code → Instruction
open SuperMethod.MethodFlow (Answer Dispatcher)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Classes.Restricted (RestrictedKey)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq Cell)
open SuperErrors (typeCtor)
open SuperErrors.ErrorFlow (errorObject error_effect)

def rhs : Bool → Instruction V
  | false => .done .undef
  | true => ObjectBox.BoxFlow.record []

theorem rhs_effect (write h) : effect (rhs write) h = some (operand h write) := by
  cases write with
  | false => rfl
  | true => exact ObjectBox.BoxFlow.record_effect ..

def blocked (s : Scope) (target : Selection) (k : RestrictedKey) (write : Bool) :
    Instruction Unit :=
  (select s target).bind fun pair =>
  insist (decide (pair.2.kind ≠ .generator)) <|
  (rhs write).bind fun value =>
  (inherited s pair.1 k write value).bind fun _ =>
  (errorObject typeCtor).bind fun err =>
  .read fun t => insist (SuperErrors.byConstructor t err "TypeError") (.done ())

theorem blocked_iff {s target k write h t} :
    Flow.Runs machine (blocked s target k write) h () t ↔ Blocked s h target k write t := by
  rw [blocked,Flow.Linear.joined]
  constructor
  · rintro ⟨⟨fn,f⟩,u,chosen,rest⟩
    rw [select_effect,selected] at chosen
    obtain ⟨owner,initial,chosen⟩ := GeneratorMeta.unpack chosen
    obtain ⟨⟨x,w⟩,read,chosen⟩ := GeneratorMeta.unpack chosen
    cases x <;> try cases chosen
    obtain ⟨_,find,eq⟩ := GeneratorMeta.unpack chosen
    cases eq
    by_cases kind : f.kind ≠ .generator
    · rw [decide_eq_true kind,insist,ite_eq_left (Eq.refl true),Flow.Linear.joined] at rest
      obtain ⟨v,middle,first,ran⟩ := rest
      rw [rhs_effect] at first
      have eq := Option.some.inj first
      have vx : (operand u write).1 = v := congrArg Prod.fst eq
      have wx : (operand u write).2 = middle := congrArg Prod.snd eq
      subst v middle
      obtain ⟨⟨⟩,_,hit,caught⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨found,raised,rfl⟩ := inherited_iff.mp hit
      obtain ⟨err,last,made,seen⟩ := Flow.Linear.joined.mp caught
      rw [error_effect] at made
      rw [Flow.Runs.read_iff] at seen
      cases ok : SuperErrors.byConstructor last err "TypeError" with
      | false => rw [ok] at seen; cases seen
      | true =>
        rw [ok] at seen
        cases seen
        exact ⟨owner,_,_,f,err,initial,read_iff.mp read,find,kind,found,raised,made,ok⟩
    · rw [decide_eq_false kind] at rest
      cases rest
  · rintro ⟨owner,fn,u,f,err,initial,read,find,kind,hit,raised,made,seen⟩
    refine ⟨(fn,f),u,?_,?_⟩
    · rw [select_effect,selected]
      exact GeneratorMeta.repack initial (GeneratorMeta.repack (read_iff.mpr read)
        (GeneratorMeta.repack find rfl))
    rw [decide_eq_true kind,insist,ite_eq_left (Eq.refl true),Flow.Linear.joined]
    refine ⟨_,_,rhs_effect write u,Flow.Runs.bind_iff.mpr
      ⟨(),_,inherited_iff.mpr ⟨hit,raised,rfl⟩,Flow.Linear.joined.mpr ⟨err,t,?_,?_⟩⟩⟩
    · rw [error_effect]; exact made
    · rw [Flow.Runs.read_iff,seen]; exact .done

theorem blocked_effect (s target k write h) :
    effect (blocked s target k write) h = (s.block h target k write).map receipt := by
  refine effect_of_implements (f := fun h => (s.block h target k write).map receipt) ?_ h
  intro u _ t
  rename_i a
  cases a
  rw [blocked_iff,← block_iff]
  dsimp only
  cases s.block u target k write with
  | none => exact ⟨(fun no => nomatch no),fun no => nomatch no⟩
  | some z => constructor <;> intro eq <;> cases eq <;> rfl

end JsProof.Test262.ClassShape.ShapeFlow
