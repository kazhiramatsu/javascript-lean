import FlowClassElementsVector

/-!
A comparison list evaluates each element in order. Generator creation is
distinct from the first next call, which must suspend with a value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ElementFlow
open Values Objects ClassFlow Elements
open Flow (Runs)
open Flow.Effect (Implements)

variable {h t : Store} {d : Datum} {c : Subject}

def fieldValue (receiver : ObjectId) (name : String) : ProgramStep Datum :=
  (dataValue receiver name).bind fun
    | .primitive v => .done v
    | _ => .blocked "expected a primitive class field"

theorem field_value (receiver : ObjectId) (name : String) :
    Runs machine (fieldValue receiver name) h d t ↔
      readData h receiver name = some (.primitive d) ∧ h = t := by
  rw [fieldValue,Reads.next (data_value receiver name)]
  constructor
  · rintro ⟨val,found,run⟩
    cases val <;> cases run
    exact ⟨found,rfl⟩
  · rintro ⟨found,rfl⟩
    exact ⟨_,found,.done⟩

def invokeValue (i : Invocation) : ProgramStep Datum :=
  Flow.ObjectEffect.normal (call 1 i) .done

theorem invoke_value (i : Invocation) :
    Runs machine (invokeValue i) h d t ↔
      invoke (applyCode 1) h i = some (.normal d,t) := by
  rw [invokeValue,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨_,_,ok,last⟩; cases last; exact (call_iff 1 i).mp ok
  · exact fun run => ⟨_,_,(call_iff 1 i).mpr run,.done⟩

def firstYield (i : Invocation) : ProgramStep Datum :=
  (generator i).bind fun id =>
  Flow.ObjectEffect.normal (resumeAt 1 id) fun
    | ⟨v,false⟩ => .done v
    | _ => .blocked "expected a yield"

theorem first_yield (i : Invocation) :
    Runs machine (firstYield i) h d t ↔ resumeOne h i = some (d,t) := by
  rw [firstYield,Runs.bind_iff]
  constructor
  · rintro ⟨id,s,start,next⟩
    obtain ⟨⟨v,done⟩,_,step,last⟩ := Flow.ObjectEffect.normal_iff.mp next
    cases done <;> cases last
    have created : Generators.start h i = some (id,s) := (generator_iff i).mp start
    have ran : Generators.next (applyCode 1) s id = some (.normal ⟨d,false⟩,t) :=
      (resume_at 1 id).mp step
    rw [resumeOne,created]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ran]
    rfl
  · intro done
    obtain ⟨id,s,_,start,_,_,_,step⟩ := resumed done
    exact ⟨id,s,(generator_iff i).mpr start,Flow.ObjectEffect.normal_iff.mpr
      ⟨_,_,(resume_at 1 id).mpr step,.done⟩⟩

def scalar (c : Subject) : Scalar → ProgramStep Datum
  | .field s name => choose (c.public s name) fun
    | .field false _ => fetch (fun h => bound h (c.source s)) fun r => fieldValue r name
    | _ => .blocked "expected a public field"
  | .call s name => choose (c.public s name) fun
    | .constant _ => invokeValue (c.invoke s name)
    | _ => .blocked "expected a constant method"
  | .resume s name => choose (c.public s name) fun
    | .generator _ => firstYield (c.invoke s name)
    | _ => .blocked "expected a generator method"

private theorem read_field (r : ObjectId) (name : String) :
    Runs machine (fieldValue r name) h d t ↔
      (do
        let .primitive v ← readData h r name | none
        return (v,h)) = some (d,t) := by
  rw [field_value]
  cases readData h r name with
  | none => constructor; rintro ⟨bad,_⟩; cases bad; intro bad; cases bad
  | some v =>
    cases v with
    | primitive v =>
      change some (Objects.Value.primitive v) = some (.primitive d) ∧ h = t ↔
        some (v,h) = some (d,t)
      rw [Option.some.injEq,Objects.Value.primitive.injEq,Option.some.injEq,Prod.mk.injEq]
    | _ => constructor; rintro ⟨bad,_⟩; cases bad; intro bad; cases bad

private theorem call_value (i : Invocation) :
    Runs machine (invokeValue i) h d t ↔
      (do
        let (.normal v,next) ← invoke (applyCode 1) h i | none
        return (v,next)) = some (d,t) := by
  rw [invoke_value]
  cases invoke (applyCode 1) h i with
  | none => constructor <;> intro bad <;> cases bad
  | some pair =>
    obtain ⟨result,next⟩ := pair
    cases result <;> constructor <;> intro eq <;> cases eq <;> rfl

theorem scalar_iff (a : Scalar) :
    Runs machine (scalar c a) h d t ↔ Elements.eval c h a = some (d,t) := by
  cases a with
  | field s name =>
    rw [scalar,Elements.eval]
    cases c.public s name with
    | none => exact Implements.blocked _
    | some member =>
      cases member with
      | field hidden _ =>
        cases hidden with
        | true => exact Implements.blocked _
        | false =>
          dsimp only [choose,fetch,Option.bind_eq_bind,Option.bind_some]
          rw [Runs.read_iff]
          cases bound h (c.source s) with
          | none => exact Implements.blocked _
          | some r => exact read_field r name
      | _ => exact Implements.blocked _
  | call s name =>
    rw [scalar,Elements.eval]
    cases c.public s name with
    | none => exact Implements.blocked _
    | some member =>
      cases member with
      | constant => exact call_value _
      | _ => exact Implements.blocked _
  | resume s name =>
    rw [scalar,Elements.eval]
    cases c.public s name with
    | none => exact Implements.blocked _
    | some member =>
      cases member with
      | generator => exact first_yield _
      | _ => exact Implements.blocked _

def values (c : Subject) (xs : List Scalar) := Flow.Events.compile (scalar c) xs

theorem values_iff {xs : List Scalar} {vs : List Datum} :
    Runs machine (values c xs) h vs t ↔ evalList c h xs = some (vs,t) := by
  rw [evalList_iff]
  induction xs generalizing h vs with
  | nil =>
    constructor
    · intro run; cases run; exact .done
    · intro ok; cases ok; exact .done
  | cons x xs ih =>
    rw [values,Flow.Events.cons]
    constructor
    · rintro ⟨_,_,_,first,tail,rfl⟩
      exact .step ((scalar_iff _).mp first) (ih.mp tail)
    · intro ok
      cases ok with
      | step one more => exact ⟨_,_,_,(scalar_iff _).mpr one,ih.mpr more,rfl⟩

end JsProof.Test262.Classes.ElementFlow
